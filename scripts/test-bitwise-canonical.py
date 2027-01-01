#!/usr/bin/env python3
"""Check that native bitwise reduction requires the canonical Prelude definitions."""

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "bitwise"

# actual-* state the result of the definitions as written. Those definitions are
# not the Prelude definitions, so the kernel must unfold them and accept.
# forged-*, wrong-*, and proof-of-false claim the native result and must fail.
EXPECT_ACCEPT = {"actual-land.ndjson", "actual-lor.ndjson", "actual-xor.ndjson"}


def run(kernel: str, path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [kernel, "--workers", "1", str(path)],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--kernel", default=str(ROOT / "bin" / "lanoda-kernel.lsh"))
    args = parser.parse_args()
    failed = 0
    for path in sorted(FIXTURES.glob("*.ndjson")):
        result = run(args.kernel, path)
        accepted = result.returncode == 0
        expect = path.name in EXPECT_ACCEPT
        if accepted != expect:
            failed += 1
            print(f"{path.name}: expected {'accept' if expect else 'reject'}, exit {result.returncode}")
            if result.stderr:
                print(result.stderr.strip())
        else:
            print(f"{path.name}: {'accepted' if accepted else 'rejected'}")
    if failed:
        print(f"{failed} failures")
        return 1
    print("0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
