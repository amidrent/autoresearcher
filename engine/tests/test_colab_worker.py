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


MATRIX = json.loads((SCRIPT.parents[1] / "internal/proof/colab_runtime_matrix.json").read_bytes())


def profile(gpu):
    tier, = [t for t in MATRIX["tiers"].values() if gpu in t["gpu_cascade_order"]]
    model = MATRIX["models"][tier["model_key"]]
    return dict(idle=900, wall=5700, gpu=gpu, repo=model["hf_repo"], revision=model["hf_revision_sha"],
                prompt_family="kimina_v1" if gpu == "T4" else "goedel_v2", model_len=model["default_max_model_len"],
                sampling={"n": 16})


def messages(*roles):
    return [{"role": role, "content": "test"} for role in roles]


class TestColabWorker(unittest.TestCase):
    def test_profiles_reject_substitution_before_install(self):
        expected = set()
        for gpu in ("H100", "A100", "L4", "T4"):
            config = profile(gpu)
            expected.add((gpu, config["repo"], config["revision"], config["prompt_family"]))
            for change in (dict(revision="f" * 40), dict(repo="other"),
                           dict(prompt_family="goedel_v2" if gpu == "T4" else "kimina_v1")):
                with (self.subTest(gpu=gpu, change=change), patch.object(worker.Lifetime, "install") as watch,
                      patch.object(worker.subprocess, "run") as install, self.assertRaises(ValueError)):
                    worker.initialize(dict(config, **change))
                watch.assert_called_once()
                install.assert_not_called()
        self.assertEqual(expected, worker.ALLOWED_PROFILES)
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
                worker.initialize(profile("L4"))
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
        for gpu, mem, sm, mode in [("T4", 14336, (7, 5), "float16"), ("L4", 23034, (8, 9), "fp8_per_tensor"),
                                   ("H100", 81000, (9, 0), "fp8_per_tensor"),
                                   ("A100", 81000, (8, 0), "bfloat16")]:
            self.assertEqual(worker.precision(gpu, "NVIDIA " + gpu, mem, sm), mode)
        for args in [("T4", "Tesla T4", 14335, (7, 5)), ("T4", "Tesla T4", 14912, (7, 4)),
                     ("A100", "A100", 81000, (7, 5)), ("A100", "A100", 40960, (8, 0)), ("L4", "H100", 81000, (9, 0)),
                     ("G4", "G4", 81000, (9, 0)), ("L4", "L4", 23034, (8, 0))]:
            with self.assertRaises((ValueError, KeyError)):
                worker.precision(*args)

    def test_pinned_loader(self):
        for gpu, name, mem, sm, want_quant, want_mode in [
            ("T4", "Tesla T4", 14912, (7, 5), None, "float16"),
            ("H100", "NVIDIA H100", 81000, (9, 0), "fp8", "fp8_per_tensor"),
            ("L4", "NVIDIA L4", 23034, (8, 9), "fp8", "fp8_per_tensor"),
            ("A100", "NVIDIA A100-SXM4-80GB", 81251, (8, 0), None, "bfloat16"),
        ]:
            config = profile(gpu)
            torch, vllm = Mock(), Mock()
            torch.cuda.get_device_properties.return_value = types.SimpleNamespace(name=name, total_memory=mem << 20)
            torch.cuda.get_device_capability.return_value = sm
            with (patch.dict("sys.modules", {"torch": torch, "vllm": vllm}), patch.dict(worker.os.environ, {}),
                  patch.object(worker.Lifetime, "install"), patch.object(worker.subprocess, "run"),
                  patch("builtins.print") as printed):
                state = worker.initialize(config)
            self.assertEqual(state[3:], (config["prompt_family"], config["model_len"]))
            kwargs = vllm.LLM.call_args.kwargs
            self.assertEqual(kwargs["dtype"], "float16" if gpu == "T4" else "bfloat16")
            self.assertFalse(kwargs["trust_remote_code"])
            self.assertEqual(kwargs["revision"], config["revision"])
            self.assertEqual(kwargs["tokenizer_revision"], config["revision"])
            self.assertEqual(kwargs["quantization"], want_quant)
            self.assertEqual(kwargs["load_format"], "safetensors")
            printed.assert_called_once_with("AR_READY:" + want_mode, flush=True)

    def test_closed_messages_and_context_guard(self):
        model = Mock()
        tokenizer = model.get_tokenizer.return_value
        state = (Mock(), model, types.SimpleNamespace(max_tokens=2048), "kimina_v1", 16384)
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "request"
            for msgs in [None, [], {}, [None, {}], messages("user"), messages("system", "assistant"),
                         messages("system", "user", "user", "system"), messages("system", "user") * 5,
                         *[[dict(msg, **change), messages("user")[0]] for msg in messages("system")
                           for change in (dict(extra=True), dict(role=1), dict(content=None), dict(content=" "))]]:
                source.write_text(json.dumps({"messages": msgs}))
                with self.subTest(msgs=msgs), self.assertRaises(ValueError):
                    worker.generate(state, source)
            tokenizer.apply_chat_template.assert_not_called()
            source.write_text(json.dumps({"messages": messages("system", "user")}))
            tokenizer.encode.return_value = range(14337)
            with self.assertRaisesRegex(ValueError, "prompt exceeds max_model_len"):
                worker.generate(state, source)
            model.generate.assert_not_called()

    def test_digest_bound_ordered_batch(self):
        life, model = Mock(), Mock()
        model.get_tokenizer.return_value.encode.return_value = [1] * 5
        state = (life, model, types.SimpleNamespace(n=2, max_tokens=3), "goedel_v2", 8)
        outputs = [types.SimpleNamespace(index=i, text=str(i)) for i in (1, 0)]
        model.generate.return_value = [types.SimpleNamespace(outputs=outputs)]
        with tempfile.TemporaryDirectory() as directory:
            source, dest = (Path(directory) / name for name in ("in", "out"))
            for i in range(4):
                for family, first in [("goedel_v2", ["user"]), ("kimina_v1", ["system", "user"])]:
                    state = (*state[:3], family, 8)
                    source.write_text(json.dumps({"messages": messages(*(first + ["assistant", "user"] * i))}))
                    worker.generate(state, source, dest)
                    self.assertEqual(json.loads(dest.read_text()), {
                        "prompt_sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "candidates": ["0", "1"]})
            outputs.pop()
            with self.assertRaises(ValueError):
                worker.generate(state, source, dest)
            source.write_text('{"messages":[{}],"url":"bad"}')
            with self.assertRaises(ValueError):
                worker.generate(state, source, dest)
