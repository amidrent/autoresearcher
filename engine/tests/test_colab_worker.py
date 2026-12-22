"""CPU-only contract tests for the persistent Colab kernel."""

import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import types
import unittest
from unittest.mock import Mock, patch


SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "ar-colab-worker.py"
SPEC = importlib.util.spec_from_file_location("ar_worker", SCRIPT)
worker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(worker)


class TestColabWorker(unittest.TestCase):
    def test_termination_precedes_even_failed_install(self):
        events = []

        def install(cmd, check):
            self.assertEqual(cmd[:3], ["uv", "pip", "install"])
            self.assertIn("vllm==0.35.0", cmd)
            self.assertIn("-q", cmd)
            self.assertEqual(worker.os.environ.get("HF_HUB_DISABLE_PROGRESS_BARS"), "1")
            self.assertTrue(check)
            events.append("install")
            raise RuntimeError("offline")

        with (patch.dict(worker.os.environ, {"HF_HUB_DISABLE_PROGRESS_BARS": "0"}), patch.object(worker.subprocess, "run", install),
              patch.object(worker.threading, "Thread") as thread):
            thread.return_value.start.side_effect = lambda: events.append("watch")
            with self.assertRaises(RuntimeError):
                worker.initialize({"idle": 900, "wall": 5700})
            self.assertTrue(thread.call_args.kwargs["daemon"])
            self.assertEqual(events, ["watch", "install"])

    def test_idle_wall_and_unassign(self):
        google = Mock()
        modules = {"google": google, "google.colab": google.colab, "google.colab.runtime": google.colab.runtime}
        with (patch.object(worker.time, "monotonic") as now, patch.dict("sys.modules", modules),
              patch.object(worker.os, "_exit") as leave):
            now.return_value = 0
            life = worker.Lifetime(900, 5700)
            now.return_value = 899
            self.assertEqual(life.remaining(), 1)
            now.return_value = 5600
            life.touch()
            self.assertEqual(life.remaining(), 100)
            now.return_value = 5700
            life.watch()
            google.colab.runtime.unassign.assert_called_once_with()
            leave.assert_called_once_with(99)
            google.colab.runtime.unassign.side_effect = RuntimeError()
            with self.assertRaises(RuntimeError):
                life.watch()
            self.assertEqual(leave.call_count, 2)

    def test_closed_precision_and_hardware(self):
        for gpu, mem, sm, mode in [("L4", 23034, (8, 9), "fp8_per_tensor"),
                                   ("H100", 81000, (9, 0), "fp8_per_tensor"),
                                   ("A100", 81000, (8, 0), "bfloat16")]:
            self.assertEqual(worker.precision(gpu, "NVIDIA " + gpu, mem, sm), mode)
        for args in [("A100", "A100", 40960, (8, 0)), ("L4", "H100", 81000, (9, 0)),
                     ("G4", "G4", 81000, (9, 0)), ("L4", "L4", 23034, (8, 0))]:
            with self.assertRaises((ValueError, KeyError)):
                worker.precision(*args)

    def test_pinned_loader(self):
        for gpu, name, mem, sm, want_quant, want_mode in [
            ("L4", "NVIDIA L4", 23034, (8, 9), "fp8", "fp8_per_tensor"),
            ("A100", "NVIDIA A100-SXM4-80GB", 81251, (8, 0), None, "bfloat16"),
        ]:
            config = dict(idle=900, wall=5700, gpu=gpu, repo="example", revision="a" * 40,
                          model_len=16384, sampling={"n": 16})
            torch, vllm = Mock(), Mock()
            torch.cuda.get_device_properties.return_value = types.SimpleNamespace(name=name, total_memory=mem << 20)
            torch.cuda.get_device_capability.return_value = sm
            with (patch.dict("sys.modules", {"torch": torch, "vllm": vllm}), patch.dict(worker.os.environ, {}),
                  patch.object(worker.Lifetime, "install"), patch.object(worker.subprocess, "run"),
                  patch("builtins.print") as printed):
                worker.initialize(config)
            kwargs = vllm.LLM.call_args.kwargs
            self.assertFalse(kwargs["trust_remote_code"])
            self.assertEqual(kwargs["revision"], config["revision"])
            self.assertEqual(kwargs["tokenizer_revision"], config["revision"])
            self.assertEqual(kwargs["quantization"], want_quant)
            self.assertEqual(kwargs["load_format"], "safetensors")
            printed.assert_called_once_with("AR_READY:" + want_mode, flush=True)

    def test_digest_bound_ordered_batch(self):
        life, model = Mock(), Mock()
        state = (life, model, types.SimpleNamespace(n=2))
        outputs = [types.SimpleNamespace(index=i, text=str(i)) for i in (1, 0)]
        model.generate.return_value = [types.SimpleNamespace(outputs=outputs)]
        with tempfile.TemporaryDirectory() as directory:
            source, dest = (Path(directory) / name for name in ("in", "out"))
            for i in range(4):
                source.write_text(json.dumps({"messages": [{}] * (2 * i + 1)}))
                worker.generate(state, source, dest)
                self.assertEqual(json.loads(dest.read_text()), {
                    "prompt_sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "candidates": ["0", "1"]})
            outputs.pop()
            with self.assertRaises(ValueError):
                worker.generate(state, source, dest)
            source.write_text('{"messages":[{}],"url":"bad"}')
            with self.assertRaises(ValueError):
                worker.generate(state, source, dest)
