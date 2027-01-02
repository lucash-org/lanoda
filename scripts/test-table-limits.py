#!/usr/bin/env python3
"""Check exports that need the larger limb tables and the wider binder bounds."""
import argparse
import json
import pathlib
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)

META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.35.0"}}}'


def dump(record):
    return json.dumps(record, separators=(",", ":"), ensure_ascii=False)


def run(kernel, path):
    done = subprocess.run([kernel, "--fuel", "2000000", path], capture_output=True, timeout=900)
    output = (done.stdout + done.stderr).decode(errors="replace")
    return done.returncode, output


def binder_chain(depth):
    lines = [META, '{"ie":0,"sort":0}', '{"in":1,"str":{"pre":0,"str":"P"}}']
    # Prop is ie 0. Each arrow adds one binder, so the last body sees depth binders.
    lines.append('{"ie":1,"const":{"name":1,"us":[]}}')
    previous = 1
    for index in range(depth):
        node = index + 2
        lines.append(dump({"ie": node, "forallE": {"binderInfo": "default", "body": previous, "name": 1, "type": 1}}))
        previous = node
    lines.append('{"in":2,"str":{"pre":0,"str":"chain"}}')
    lines.append(dump({"axiom": {"isUnsafe": False, "levelParams": [], "name": 2, "type": previous}}))
    # The compiled kernel refuses an unknown axiom after it has stored the type.
    # A width fault happens earlier, while the type is interned.
    return "\n".join(lines) + "\n"


def large_natural(limbs):
    # One limb holds 30 bits. 2^26 limbs was the old table capacity.
    value = (1 << (30 * limbs)) - 1
    prefix = (pathlib.Path(__file__).resolve().parent.parent / "fixtures" / "natural-certificates.ndjson").read_text(encoding="utf-8").splitlines()[:51]
    prefix.extend([
        dump({"ie": 36, "natVal": str(value)}),
        '{"in":12,"str":{"pre":0,"str":"n"}}',
        '{"def":{"all":[12],"hints":{"regular":1},"levelParams":[],"name":12,"safety":"safe","type":1,"value":36}}',
    ])
    return "\n".join(prefix) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True)
    options = parser.parse_args()
    failures = []
    with tempfile.TemporaryDirectory() as folder:
        binder = pathlib.Path(folder) / "binders.ndjson"
        binder.write_text(binder_chain(65536), encoding="utf-8")
        status, output = run(options.kernel, binder)
        if "does not fit in nodeBound" in output or "does not fit in nodeFree" in output:
            failures.append(f"binder chain hit a width limit: {output.strip()}")
        elif "unknown constant" not in output:
            failures.append(f"binder chain did not reach the declaration check: {output.strip()}")

        natural = pathlib.Path(folder) / "limbs.ndjson"
        natural.write_text(large_natural(200000), encoding="utf-8")
        status, output = run(options.kernel, natural)
        if "out of bounds for limbs" in output or "out of bounds for work" in output:
            failures.append(f"large natural hit a limb limit: {output.strip()}")
        elif status != 0 or "Verification is COMPLETE" not in output:
            failures.append(f"large natural was not accepted: {output.strip()}")

    root = pathlib.Path(__file__).resolve().parent.parent
    storage = {}
    for line in (root / "kernel" / "storage.txt").read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) >= 3:
            storage[parts[0]] = (parts[1], int(parts[2]))
    expected = {
        "limbs": ("i64", 29),
        "work": ("i64", 26),
        "dividend": ("i64", 26),
        "divisor": ("i64", 26),
        "quotient": ("i64", 26),
        "naturalStart": ("i64", 26),
        "naturalSize": ("i64", 26),
        "naturalNext": ("i64", 26),
        "nodeBound": ("u32", 29),
        "nodeFree": ("u32", 29),
        "nodeTag": ("u8", 29),
    }
    for name, want in expected.items():
        if storage.get(name) != want:
            failures.append(f"{name} is {storage.get(name)}, expected {want}")
    machine = (root / "kernel" / "machine.lsh").read_text(encoding="utf-8")
    if "limbSpan=536870912" not in machine or "naturalSpan=67108864" not in machine:
        failures.append("worker limb spans do not match the limb tables")
    if "nodeSpan=536870912" not in machine:
        failures.append("worker node span does not match the node tables")

    for failure in failures:
        print(f"FAIL {failure}")
    if failures:
        return 1
    print("table-limit cases passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
