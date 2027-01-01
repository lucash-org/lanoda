#!/usr/bin/env python3
"""Generate the compact canonical gate from a Lean 4.35 export of Nat.land, Nat.lor and Nat.xor."""

import json
import sys
from pathlib import Path

MARKER = "LANODABITWISE1"
ROOTS = ("Nat.land", "Nat.lor", "Nat.xor")


def load_export(path):
    names = {0: ""}
    levels = {}
    exprs = {}
    decls = {}
    for line in Path(path).read_text().splitlines():
        row = json.loads(line)
        if "in" in row and "str" in row:
            pre = row["str"]["pre"]
            names[row["in"]] = (names[pre] + "." if pre else "") + row["str"]["str"]
        elif "in" in row and "num" in row:
            pre = row["num"]["pre"]
            names[row["in"]] = (names[pre] + "." if pre else "") + str(row["num"]["i"])
        elif "il" in row:
            if "succ" in row:
                levels[row["il"]] = ("succ", row["succ"])
            elif "param" in row:
                levels[row["il"]] = ("param", row["param"])
            elif "max" in row:
                levels[row["il"]] = ("max", row["max"][0], row["max"][1])
            elif "imax" in row:
                levels[row["il"]] = ("imax", row["imax"][0], row["imax"][1])
            else:
                levels[row["il"]] = ("zero",)
        elif "ie" in row:
            ie = row["ie"]
            if "bvar" in row:
                exprs[ie] = ("bvar", row["bvar"])
            elif "sort" in row:
                exprs[ie] = ("sort", row["sort"])
            elif "const" in row:
                exprs[ie] = ("const", row["const"]["name"], tuple(row["const"]["us"]))
            elif "app" in row:
                exprs[ie] = ("app", row["app"]["fn"], row["app"]["arg"])
            elif "lam" in row:
                exprs[ie] = ("lam", row["lam"]["type"], row["lam"]["body"])
            elif "forallE" in row:
                exprs[ie] = ("forallE", row["forallE"]["type"], row["forallE"]["body"])
            elif "letE" in row:
                exprs[ie] = ("letE", row["letE"]["type"], row["letE"]["value"], row["letE"]["body"])
            elif "proj" in row:
                exprs[ie] = ("proj", row["proj"]["struct"], row["proj"]["typeName"], row["proj"]["idx"])
            elif "natVal" in row:
                exprs[ie] = ("natVal", str(row["natVal"]))
            elif "strVal" in row:
                exprs[ie] = ("strVal", row["strVal"])
            else:
                raise SystemExit(f"unknown expression {row}")
        for key, kind in (
            ("def", 2),
            ("thm", 3),
            ("axiom", 1),
            ("opaque", 4),
            ("quot", 5),
        ):
            if key in row:
                item = row[key]
                decls[item["name"]] = {
                    "kind": kind,
                    "levels": list(item.get("levelParams", [])),
                    "type": item["type"],
                    "value": item.get("value", 0) if key in ("def", "thm", "opaque") else 0,
                    "name": names[item["name"]],
                }
        if "inductive" in row:
            block = row["inductive"]
            for item in block["types"]:
                decls[item["name"]] = {
                    "kind": 6,
                    "levels": list(item.get("levelParams", [])),
                    "type": item["type"],
                    "value": 0,
                    "name": names[item["name"]],
                }
            for item in block["ctors"]:
                decls[item["name"]] = {
                    "kind": 7,
                    "levels": list(item.get("levelParams", [])),
                    "type": item["type"],
                    "value": 0,
                    "name": names[item["name"]],
                }
            for item in block["recs"]:
                decls[item["name"]] = {
                    "kind": 8,
                    "levels": list(item.get("levelParams", [])),
                    "type": item["type"],
                    "value": 0,
                    "name": names[item["name"]],
                }
    return names, levels, exprs, decls


class Builder:
    def __init__(self, names, levels, exprs, decls):
        self.names = names
        self.levels = levels
        self.exprs = exprs
        self.decls = decls
        self.by_name = {item["name"]: name for name, item in decls.items()}
        self.slots = {}
        self.order = []
        self.patterns = [None]
        self.level_pats = [None]
        self.pairs = [None]
        self.literals = [None]
        self.literal_bytes = []
        self.params = []
        self.pattern_memo = {}
        self.level_memo = {}
        self.pair_memo = {}
        self.literal_memo = {}

    def slot(self, name):
        if name not in self.decls:
            raise SystemExit(f"missing declaration {self.names.get(name, name)}")
        if name not in self.slots:
            self.slots[name] = len(self.order) + 1
            self.order.append(name)
        return self.slots[name]

    def add_pattern(self, tag, left, right):
        self.patterns.append((tag, left, right))
        return len(self.patterns) - 1

    def add_level(self, tag, left, right):
        key = (tag, left, right)
        if key in self.level_memo:
            return self.level_memo[key]
        self.level_pats.append(key)
        self.level_memo[key] = len(self.level_pats) - 1
        return self.level_memo[key]

    def add_pair(self, first, second):
        key = (first, second)
        if key in self.pair_memo:
            return self.pair_memo[key]
        self.pairs.append(key)
        self.pair_memo[key] = len(self.pairs) - 1
        return self.pair_memo[key]

    def add_literal(self, text):
        if text in self.literal_memo:
            return self.literal_memo[text]
        start = len(self.literal_bytes)
        encoded = text.encode()
        self.literal_bytes.extend(encoded)
        self.literals.append((start, len(encoded)))
        self.literal_memo[text] = len(self.literals) - 1
        return self.literal_memo[text]

    def level_pattern(self, level):
        if level == 0:
            return self.add_level(1, 0, 0)
        item = self.levels[level]
        if item[0] == "zero":
            return self.add_level(1, 0, 0)
        if item[0] == "succ":
            return self.add_level(2, self.level_pattern(item[1]), 0)
        if item[0] == "max":
            return self.add_level(3, self.level_pattern(item[1]), self.level_pattern(item[2]))
        if item[0] == "imax":
            return self.add_level(4, self.level_pattern(item[1]), self.level_pattern(item[2]))
        if item[0] == "param":
            if item[1] not in self.params:
                raise SystemExit(f"level parameter {self.names[item[1]]} is not a parameter of the declaration")
            return self.add_level(5, self.params.index(item[1]), 0)
        raise SystemExit(f"unknown level {item}")

    def level_list(self, levels):
        head = 0
        for level in reversed(levels):
            head = self.add_pair(self.level_pattern(level), head)
        return head

    def pattern(self, term):
        key = (term, tuple(self.params))
        if key in self.pattern_memo:
            return self.pattern_memo[key]
        found = self.pattern_uncached(term)
        self.pattern_memo[key] = found
        return found

    def pattern_uncached(self, term):
        item = self.exprs[term]
        kind = item[0]
        if kind == "bvar":
            return self.add_pattern(1, item[1], 0)
        if kind == "sort":
            return self.add_pattern(2, self.level_pattern(item[1]), 0)
        if kind == "const":
            return self.add_pattern(3, self.slot(item[1]), self.level_list(item[2]))
        if kind == "app":
            return self.add_pattern(4, self.pattern(item[1]), self.pattern(item[2]))
        if kind == "lam":
            return self.add_pattern(5, self.pattern(item[1]), self.pattern(item[2]))
        if kind == "forallE":
            return self.add_pattern(6, self.pattern(item[1]), self.pattern(item[2]))
        if kind == "letE":
            body = self.add_pair(self.pattern(item[2]), self.pattern(item[3]))
            return self.add_pattern(7, self.pattern(item[1]), body)
        if kind == "proj":
            pair = self.add_pair(self.slot(item[2]), item[3])
            return self.add_pattern(8, self.pattern(item[1]), pair)
        if kind == "natVal":
            return self.add_pattern(9, self.add_literal(item[1]), 0)
        if kind == "strVal":
            return self.add_pattern(10, self.add_literal(item[1]), 0)
        raise SystemExit(f"unknown term {item}")

    def build(self):
        for root in ROOTS:
            if root not in self.by_name:
                raise SystemExit(f"export has no {root}")
            self.slot(self.by_name[root])
        index = 0
        records = []
        while index < len(self.order):
            name = self.order[index]
            decl = self.decls[name]
            self.params = decl["levels"]
            type_pattern = self.pattern(decl["type"])
            value_pattern = self.pattern(decl["value"]) if decl["value"] else 0
            records.append((decl["kind"], len(decl["levels"]), type_pattern, value_pattern, decl["name"]))
            index += 1
        return records


def u16(value):
    if not 0 <= value <= 65535:
        raise SystemExit(f"{value} does not fit in 16 bits")
    return value.to_bytes(2, "big")


def u8(value):
    if not 0 <= value <= 255:
        raise SystemExit(f"{value} does not fit in 8 bits")
    return bytes([value])


def encode(builder, records):
    blob = bytearray()
    blob += u16(len(records))
    for kind, levels, typ, value, _name in records:
        blob += u8(kind) + u8(levels) + u16(typ) + u16(value)
    blob += u16(len(builder.patterns) - 1)
    for tag, left, right in builder.patterns[1:]:
        blob += u8(tag) + u16(left) + u16(right)
    blob += u16(len(builder.level_pats) - 1)
    for tag, left, right in builder.level_pats[1:]:
        blob += u8(tag) + u16(left) + u16(right)
    blob += u16(len(builder.pairs) - 1)
    for first, second in builder.pairs[1:]:
        blob += u16(first) + u16(second)
    blob += u16(len(builder.literals) - 1)
    for start, length in builder.literals[1:]:
        blob += u16(start) + u16(length)
    blob += u16(len(builder.literal_bytes))
    blob += bytes(builder.literal_bytes)
    return MARKER + blob.hex()


def decoder_source():
    root = Path(__file__).resolve().parents[1]
    return (root / "kernel" / "bitwise.lsh").read_text().split("function canon_nibble", 1)[1]


def write_kernel(path, encoded):
    chunks = [encoded[offset : offset + 3000] for offset in range(0, len(encoded), 3000)]
    keepers = []
    for index, chunk in enumerate(chunks, start=1):
        keepers.append(
            "function keep_canonical_text_%d(): boolean {\n  reject \"%s\"\n}" % (index, chunk)
        )
    text = """# typed: strong
# Generated from a Lean export. Do not edit.
declare -ga canonKind canonLevels canonType canonValue canonBound canonChecked canonParam
declare -ga patTag patLeft patRight patLevelTag patLevelLeft patLevelRight patPairFirst patPairSecond
declare -ga patLiteralStart patLiteralLength patLiteralBytes literalBytes
declare -gi canonLandIndex=0 canonLorIndex=0 canonXorIndex=0 canonReady=0 canonCount=0 canonCursor=0 canonByte=0

%s

function canon_nibble%s
""" % ("\n\n".join(keepers), decoder_source())
    Path(path).write_text(text)


def main():
    names, levels, exprs, decls = load_export(sys.argv[1])
    builder = Builder(names, levels, exprs, decls)
    records = builder.build()
    encoded = encode(builder, records)
    print(
        "declarations",
        len(records),
        "patterns",
        len(builder.patterns) - 1,
        "levels",
        len(builder.level_pats) - 1,
        "pairs",
        len(builder.pairs) - 1,
        "literals",
        len(builder.literals) - 1,
        "literal bytes",
        len(builder.literal_bytes),
        "text",
        len(encoded),
    )
    for index, record in enumerate(records, start=1):
        print(f"{index} {record[4]} kind {record[0]} levels {record[1]}")
    if len(sys.argv) > 2:
        write_kernel(sys.argv[2], encoded)


if __name__ == "__main__":
    main()
