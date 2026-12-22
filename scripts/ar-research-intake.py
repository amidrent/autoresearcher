#!/usr/bin/env python3
"""Run the same Stage 0 implementation as `autoresearcher research-intake`.

Use --binary PATH for an already built CLI. Otherwise build this checkout
with the local toolchain and module cache; never fetch dependencies at runtime.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def main(argv):
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--binary", type=Path)
    opts, flags = parser.parse_known_args(argv)
    command = ["research-intake", "--repo-root", str(ROOT), *flags]
    if opts.binary is not None:
        binary = opts.binary.absolute()
        os.execv(binary, [str(binary), *command])
    with tempfile.TemporaryDirectory(prefix="ar-research-intake-") as build:
        binary = Path(build) / "autoresearcher"
        env = dict(os.environ, GOPROXY="off", GOSUMDB="off", GOTELEMETRY="off",
                   GOTOOLCHAIN="local", GOWORK="off", GOENV="off", GOFLAGS="")
        subprocess.run(["go", "build", "-mod=readonly", "-o", binary, "./cmd/autoresearcher"],
                       cwd=ROOT, env=env, check=True)
        return subprocess.run([binary, *command]).returncode


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, subprocess.CalledProcessError):
        sys.exit("research-intake: cannot build or execute the Go CLI")
