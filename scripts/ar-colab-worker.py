"""Persistent, inference-only Colab kernel. No credentials, URLs or model code."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time


ALLOWED_PROFILES = frozenset({
    ("H100", "Goedel-LM/Goedel-Prover-V2-32B", "851bf85d329b0f819e1a44db30e05d16e07d15c0", "goedel_v2"),
    ("A100", "Goedel-LM/Goedel-Prover-V2-32B", "851bf85d329b0f819e1a44db30e05d16e07d15c0", "goedel_v2"),
    ("L4", "Goedel-LM/Goedel-Prover-V2-8B", "dfd02e6271a58375dfbf3ece0175277cf6b6a89a", "goedel_v2"),
    ("T4", "AI-MO/Kimina-Prover-RL-1.7B", "1dfd2228afcc35b16eb008a81dfc2b2707750f78", "kimina_v1"),
})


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
    minimum = {"H100": 75, "A100": 75, "L4": 20, "T4": 14}[gpu]
    if gpu not in name.replace("-", " ").split() or vram_mib < minimum * 1024:
        raise ValueError("unexpected accelerator or insufficient memory")
    if sm < ((7, 5) if gpu == "T4" else (8, 0)):
        raise ValueError("insufficient compute capability")
    if gpu == "T4":
        return "float16"
    mode = "fp8_per_tensor" if sm >= (8, 9) else "bfloat16"
    if (gpu == "A100") != (mode == "bfloat16"):
        raise ValueError("unexpected compute capability")
    return mode


def initialize(config):
    # The first exec must arm this even if package installation hangs.
    lifetime = Lifetime(config["idle"], config["wall"])
    lifetime.install()
    if (config["gpu"], config["repo"], config["revision"], config["prompt_family"]) not in ALLOWED_PROFILES:
        raise ValueError("invalid model profile")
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
        trust_remote_code=False, load_format="safetensors", dtype="float16" if mode == "float16" else "bfloat16",
        quantization="fp8" if mode == "fp8_per_tensor" else None,
        enforce_eager=True, max_model_len=config["model_len"], gpu_memory_utilization=0.90,
    )
    sampling = SamplingParams(**config["sampling"])
    lifetime.touch()
    print("AR_READY:" + mode, flush=True)
    return lifetime, model, sampling, config["prompt_family"], config["model_len"]


def generate(state, source="/content/ar-input.json", destination="/content/ar-output.json"):
    lifetime, model, sampling, prompt_family, model_len = state
    lifetime.touch()
    raw = Path(source).read_bytes()
    request = json.loads(raw)
    if not isinstance(request, dict) or set(request) != {"messages"}:
        raise ValueError("invalid request")
    msgs = request["messages"]
    first = {"goedel_v2": ["user"], "kimina_v1": ["system", "user"]}.get(prompt_family)
    if not first or not isinstance(msgs, list) or len(msgs) - len(first) not in (0, 2, 4, 6):
        raise ValueError("invalid conversation")
    roles = first + ["assistant", "user"] * ((len(msgs) - len(first)) // 2)
    for msg, role in zip(msgs, roles, strict=True):
        if (not isinstance(msg, dict) or set(msg) != {"role", "content"} or msg["role"] != role
                or not isinstance(msg["content"], str) or not msg["content"].strip()):
            raise ValueError("invalid message")
    tokenizer = model.get_tokenizer()
    prompt = tokenizer.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
    if hasattr(tokenizer, "encode") and len(tokenizer.encode(prompt)) + sampling.max_tokens > model_len:
        raise ValueError("prompt exceeds max_model_len")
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
