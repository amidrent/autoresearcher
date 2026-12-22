"""Persistent, inference-only Colab kernel. No credentials, URLs or model code."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time


class Lifetime:
    def __init__(self, idle, wall):
        if not (0 < idle <= 900 and idle < wall <= 5700):
            raise ValueError("invalid runtime lifetime")
        self.idle, self.wall = idle, wall
        self.started = self.last = time.monotonic()

    def touch(self):
        self.last = time.monotonic()

    def remaining(self):
        now = time.monotonic()
        return min(self.started + self.wall, self.last + self.idle) - now

    def watch(self):
        while (remaining := self.remaining()) > 0:
            time.sleep(min(remaining, 1))
        try:
            import google.colab.runtime

            google.colab.runtime.unassign()
        finally:
            os._exit(99)

    def install(self):
        threading.Thread(target=self.watch, name="ar-deadline", daemon=True).start()


def precision(gpu, name, vram_mib, sm):
    minimum = {"H100": 75, "A100": 75, "L4": 20}[gpu]
    if gpu not in name.replace("-", " ").split() or vram_mib < minimum * 1024:
        raise ValueError("unexpected accelerator or insufficient memory")
    mode = "fp8_per_tensor" if sm >= (8, 9) else "bfloat16"
    if (gpu == "A100") != (mode == "bfloat16"):
        raise ValueError("unexpected compute capability")
    return mode


def initialize(config):
    # The first exec must arm this even if package installation hangs.
    lifetime = Lifetime(config["idle"], config["wall"])
    lifetime.install()
    os.environ["VLLM_NO_USAGE_STATS"] = "1"
    os.environ["HF_HUB_DISABLE_TELEMETRY"] = "1"
    os.environ["HF_HUB_DISABLE_IMPLICIT_TOKEN"] = "1"
    os.environ["HF_HUB_DISABLE_PROGRESS_BARS"] = "1"
    subprocess.run(["uv", "pip", "install", "-q", "--python", sys.executable, "vllm==0.35.0"], check=True)
    import torch
    from vllm import LLM, SamplingParams

    prop = torch.cuda.get_device_properties(0)
    mode = precision(config["gpu"], prop.name, prop.total_memory // (1 << 20), torch.cuda.get_device_capability(0))
    model = LLM(
        model=config["repo"], revision=config["revision"], tokenizer_revision=config["revision"],
        trust_remote_code=False, load_format="safetensors", dtype="bfloat16",
        quantization="fp8" if mode == "fp8_per_tensor" else None,
        enforce_eager=True, max_model_len=config["model_len"], gpu_memory_utilization=0.90,
    )
    sampling = SamplingParams(**config["sampling"])
    lifetime.touch()
    print("AR_READY:" + mode, flush=True)
    return lifetime, model, sampling


def generate(state, source="/content/ar-input.json", destination="/content/ar-output.json"):
    lifetime, model, sampling = state
    lifetime.touch()
    raw = Path(source).read_bytes()
    request = json.loads(raw)
    if set(request) != {"messages"} or len(request["messages"]) not in (1, 3, 5, 7):
        raise ValueError("invalid request")
    prompt = model.get_tokenizer().apply_chat_template(
        request["messages"], tokenize=False, add_generation_prompt=True,
    )
    (batch,) = model.generate([prompt], sampling, use_tqdm=False)
    outputs = sorted(batch.outputs, key=lambda item: item.index)
    if [item.index for item in outputs] != list(range(sampling.n)):
        raise ValueError("incomplete batch")
    result = {"prompt_sha256": hashlib.sha256(raw).hexdigest(), "candidates": [item.text for item in outputs]}
    Path(destination).write_text(json.dumps(result, ensure_ascii=False), encoding="utf-8")
    lifetime.touch()


# AR_CONFIG is a host-generated projection of the embedded matrix, not a prompt.
if __name__ == "__main__":
    AR_STATE = initialize(AR_CONFIG)
