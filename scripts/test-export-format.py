#!/usr/bin/env python3
"""Test the two export formats of the compiled kernel.

Random changes of the field order and random unknown fields must not change a
verdict. A malformed record, a wrong flag and an unknown version must stop the
kernel.
"""
import argparse
import concurrent.futures
import importlib.util
import json
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("adversary", ROOT / "scripts/test-kernel-adversary.py")
adversary = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(adversary)
dump, Export, Suite = adversary.dump, adversary.Export, adversary.Suite

OLD, NEW = "3.1.0", "3.2.0"
VERSION = "expected export format 3.1.0 or 3.2.0"
FLAGS = ("hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK")
VALID = (
    "eq_refl", "family-nested-mutual-odd", "family-pprodConstructor", "natural-certificates", "quot-quotientLiftBeta",
    "string-literals", "struct-multiField", "format-pairEta", "format-pairMajor", "format-conjunctionMajor",
    "format-equalityMajor", "format-treeIdentity", "format-choiceProof", "format-quotientLift", "format-quotientSound",
    "format-textBytes",
)
UNSOUND = ("unsound-fake-quot-false", "unsound-mutual-nat-false", "unsound-mutual-iff-false", "forged-propext", "invalid-recursor-type-self")
UNKNOWN = (0, -1.5e3, True, None, "x\"y\\\u00e9", [], [1, [2, {}]], {"a": {"b": []}, "c": "}"})


def fixture(name):
    return (ROOT / "fixtures" / f"{name}.ndjson").read_text(encoding="utf-8")


def write(record):
    return json.dumps(record, separators=(",", ":"), ensure_ascii=False)


def shuffle(source, value, extra):
    if isinstance(value, list):
        return [shuffle(source, entry, extra) for entry in value]
    if not isinstance(value, dict):
        return value
    fields = [(key, shuffle(source, entry, extra)) for key, entry in value.items()]
    if extra and source.random() < 0.3:
        fields.append((f"future{source.randrange(9)}", source.choice(UNKNOWN)))
    source.shuffle(fields)
    return dict(fields)


def shuffled(text, seed, extra):
    source = random.Random(seed)
    header, *lines = text.splitlines()
    first = shuffle(source, json.loads(header), extra and f'"format":{{"version":"{NEW}"' in header)
    return "\n".join([write(first), *(write(shuffle(source, json.loads(line), extra)) for line in lines)]) + "\n"


def header(version):
    return write({"meta": {"exporter": {"name": "x", "version": "1"}, "format": {"version": version}, "lean": {"githash": "", "version": "4"}}})


def theorem(version=NEW):
    export = Export()
    export.lines = [header(version)]
    proposition = export.sort(0)
    truth = export.arrow(proposition, export.arrow(export.variable(0), export.variable(1)))
    export.theorem("identity", truth, export.function(proposition, export.function(export.variable(0), export.variable(0))))
    return export


def replaced_header(text):
    return "\n".join([text, *theorem().lines[1:]]) + "\n"


def check_versions(suite):
    for version in (OLD, NEW):
        suite.expect(f"version {version}", theorem(version))
    for version in ("4.0.0", "3.3.0", "3.0.0", "3.2.1", "2.2.0", "3.2", "3.2.0.0", "13.2.0", "3.2.00", "3.20.0", "", " 3.2.0", "3,2,0", "v3.2.0"):
        suite.expect(f"version '{version}'", theorem(version), VERSION)
    text = header(NEW)
    suite.expect("version with an escape", replaced_header(text.replace(NEW, "\\u0033.2.0")))
    suite.expect("major version with an escape", replaced_header(text.replace(NEW, "\\u0034.2.0")), VERSION)
    for label, changed, message in (
        ("version as a number", text.replace(f'"{NEW}"', "3.2"), "not canonical"),
        ("header without a version", text.replace(f'"version":"{NEW}"', '"other":0'), "missing field"),
        ("header with two versions", text.replace(f'"version":"{NEW}"', f'"version":"{NEW}","version":"4.0.0"'), "repeated field"),
        ("header with an escaped second version", text.replace(f'"version":"{NEW}"', f'"version":"{NEW}","v\\u0065rsion":"4.0.0"'), "escape in a field name"),
        ("header without a format", '{"meta":{"exporter":{"name":"","version":""},"lean":{"githash":"","version":""}}}', "missing field"),
        ("header without a meta field", "{}", "missing field"),
        ("no header", '{"ie":0,"sort":0}', "missing field"),
        ("array as a header", "[]", "not canonical"),
    ):
        suite.expect(label, replaced_header(changed), message)
    suite.expect("empty input line as a header", "\n" + "\n".join(theorem().lines) + "\n", "not canonical")
    extra = text.replace('{"meta":{', '{"note":[1],"meta":{"note":{"a":1},').replace('"lean":{', '"lean":{"note":1,')
    suite.expect("3.2.0 header with unknown fields", replaced_header(extra))
    suite.expect("3.1.0 header with unknown fields", replaced_header(extra.replace(NEW, OLD)), "unknown field in the header")
    suite.expect("header that names an exporter version only", replaced_header(header("9.9.9").replace('"version":"1"', f'"version":"{NEW}"')), VERSION)


def check_order(suite, seeds):
    for name in VALID:
        text = fixture(name)
        suite.expect(name, text)
        count = 1 if len(text) > 200000 else seeds
        for seed in range(count):
            suite.expect(f"{name} in order {seed}", shuffled(text, seed, extra=False))
            suite.expect(f"{name} with unknown fields {seed}", shuffled(text, seed, extra=True))
    for name in UNSOUND:
        for seed in range(seeds):
            suite.expect(f"{name} with unknown fields {seed}", shuffled(fixture(name), seed, extra=True), "")


def objects(value, path=()):
    if isinstance(value, dict):
        yield path, value
    entries = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
    for key, entry in entries:
        yield from objects(entry, (*path, key))


def pick_records(text):
    chosen = {}
    for position, line in enumerate(text.splitlines()):
        record = json.loads(line)
        tag = next(key for key in record if key not in ("in", "il", "ie"))
        if tag == "inductive" and not all(record[tag][part] for part in ("ctors", "recs", "types")):
            continue
        if tag == "def" and isinstance(record[tag]["hints"], str) and tag in chosen:
            continue
        chosen[tag] = position
    return chosen


def damaged(text):
    lines = text.splitlines()
    for tag, position in pick_records(text).items():
        if position == 0:
            continue
        seen = set()
        for path, value in objects(json.loads(lines[position])):
            shape = tuple(key for key in path if isinstance(key, str))
            if shape in seen:
                continue
            seen.add(shape)
            for field in value:
                place = ".".join((*shape, field))
                record = json.loads(lines[position])
                target = record
                for key in path:
                    target = target[key]
                entry = target.pop(field)
                message = "" if len(path) == 0 else "missing field"
                yield f"{tag} without {place}", lines, position, write(record), message
                marker = f'"{field}":{write(entry)}'
                target.update({"future": 0})
                again = write(record).replace('"future":0', f"{marker},{marker}")
                yield f"{tag} with two {place}", lines, position, again, "repeated field"
                yield f"{tag} with a null {place}", lines, position, write(record).replace('"future":0', f'"{field}":null'), ""


def check_fields(suite):
    seen = set()
    for name in ("format-pairEta", "format-choiceProof", "format-quotientSound", "natural-certificates", "string-literals", "hidden-index"):
        for label, lines, position, record, message in damaged(fixture(name)):
            if label in seen:
                continue
            seen.add(label)
            suite.expect(label, "\n".join([*lines[:position], record, *lines[position + 1:]]) + "\n", message)
    assert len(seen) > 200, len(seen)


def check_unknown_values(suite):
    def with_line(line):
        export = theorem()
        position = next(index for index, text in enumerate(export.lines) if '"in":1,' in text)
        export.lines[position] = line
        return export

    def with_first(line):
        export = theorem()
        export.lines.insert(1, line)
        return export

    for value in ("0", "-0", "1.5", "1e9", "-2.5E-3", '"\\u00e9\\n"', "[]", "{}", "[1,2]", '{"a":1,"b":[true,false,null]}', "[" * 40 + "]" * 40):
        suite.expect(f"unknown value {value[:20]}", with_line(f'{{"in":1,"str":{{"pre":0,"str":"first","future":{value}}}}}'))
    for value in ("", "01", "1.", ".5", "+1", "1e", "-", "tru", "True", "nul", "'a'", '"', '"\\x"', '"\\ud800"', '"\t"', "[1,]", "[,1]", "[1 2]", "[", '{"a"}', '{"a":}', '{"a":1,}', "{a:1}", '{"a":1 "b":2}', "[}", "NaN", "0x1", "[" * 100 + "]" * 100, "1 .5", "1e +2", "1e\t-2"):
        suite.expect(f"malformed unknown value {value[:20]}", with_line(f'{{"in":1,"str":{{"pre":0,"str":"first","future":{value}}}}}'), "")
    suite.expect("unknown value with a trailing space", with_line('{"in":1,"str":{"pre":0,"str":"first","future":1 }}'))
    suite.expect("unknown value that is not UTF-8", ("\n".join(with_line('{"in":1,"str":{"pre":0,"str":"first","future":"@"}}').lines) + "\n").encode().replace(b"@", b"\xff"), "invalid text encoding")
    for label, value in (
        ("two unknown fields in a nested object", '{"a":1,"a":1}'),
        ("two unknown fields around an object", '{"a":1,"b":{"a":2},"a":3}'),
        ("two unknown fields in a list", '[{"a":1},{"b":1,"b":2}]'),
        ("two unknown fields without a text", '{"":1,"":2}'),
    ):
        suite.expect(label, with_line(f'{{"in":1,"str":{{"pre":0,"str":"first","future":{value}}}}}'), "repeated field")
    for label, line in (
        ("two unknown fields of a record", '{"note":1,"in":1,"note":2,"str":{"pre":0,"str":"first"}}'),
        ("two unknown fields of a content", '{"in":1,"str":{"note":1,"pre":0,"str":"first","note":1}}'),
        ("two unknown fields after a similar name", '{"in":1,"notes":0,"not":0,"note":1,"str":{"pre":0,"str":"first"},"note":1}'),
    ):
        suite.expect(label, with_line(line), "repeated field")
    suite.expect("equal unknown fields of different objects", with_line('{"note":{"note":[{"note":1},{"note":1}],"other":{"note":2}},"in":1,"str":{"note":1,"pre":0,"str":"first"},"other":{"note":2}}'))
    many = ",".join(f'"note{index}":0' for index in range(256))
    suite.expect("256 unknown fields in one object", with_line(f'{{"in":1,"str":{{"pre":0,"str":"first"}},{many}}}'))
    suite.expect("257 unknown fields in one object", with_line(f'{{"in":1,"str":{{"pre":0,"str":"first"}},{many},"last":0}}'), "too many unknown fields")
    suite.expect("header with two unknown fields", replaced_header(header(NEW).replace('{"meta":', '{"note":1,"note":1,"meta":')), "repeated field")
    for label, line, message in (
        ("record with an unknown tag", '{"future":1}', "unsupported record"),
        ("indexed record with an unknown tag", '{"ie":0,"future":1}', "unsupported record"),
        ("expression with metadata", '{"ie":0,"mdata":{"data":{},"expr":0}}', "unsupported record"),
        ("record with two contents", '{"ie":0,"sort":0,"bvar":0}', "repeated field"),
        ("record with two declarations", '{"axiom":{},"quot":{}}', "missing field"),
        ("content without an index", '{"sort":0}', "record index"),
        ("level with an expression index", '{"ie":0,"succ":0}', "record index"),
        ("name with two indices", '{"in":1,"ie":0,"str":{"pre":0,"str":"a"}}', "record index"),
        ("array as a record", "[]", "not canonical"),
        ("index out of sequence", '{"ie":1,"sort":0}', "expression index is not sequential"),
        ("text after a record", '{"ie":0,"sort":0}}', "unexpected text after the record"),
        ("escaped second field", '{"ie":0,"sort":0,"s\\u006frt":1}', "escape in a field name"),
        ("comma at the start of a record", '{,"ie":0,"sort":0}', "expected a field name"),
        ("comma at the end of a record", '{"ie":0,"sort":0,}', "expected a field name"),
        ("records without a comma", '{"ie":0"sort":0}', "not canonical"),
    ):
        suite.expect(label, with_first(line), message)


def family(name, level, fields, flags, large=True, singleton=False, rules=None, recursor_large=None):
    export = Export()
    export.lines = [header(NEW)]
    recursor_large = large if recursor_large is None else recursor_large
    self = export.constant(name)
    identity = export.name(name)
    motive_level = "u" if recursor_large else 0
    constructors = []
    for index, types in enumerate(fields):
        kind = self
        for entry in reversed(types):
            kind = export.arrow(entry(export), kind)
        constructors.append({"cidx": index, "induct": identity, "isUnsafe": False, "levelParams": [], "name": export.name(f"{name}.c{index}"), "numFields": len(types), "numParams": 0, "type": kind})
    motive = export.arrow(self, export.sort(motive_level))
    kind = export.arrow(self, export.apply(export.variable(len(fields) + 1), export.variable(0)))
    minors = []
    for index, types in enumerate(fields):
        built = export.apply(export.constant(f"{name}.c{index}"), *(export.variable(len(types) - 1 - place) for place in range(len(types))))
        minor = export.apply(export.variable(len(types) + index), built)
        for entry in reversed(types):
            minor = export.arrow(entry(export), minor)
        minors.append(minor)
    for minor in reversed(minors):
        kind = export.arrow(minor, kind)
    kind = export.arrow(motive, kind)
    contents = []
    for index, types in enumerate(fields):
        body = export.apply(export.variable(len(types) + len(fields) - 1 - index), *(export.variable(len(types) - 1 - place) for place in range(len(types))))
        for entry in reversed(types):
            body = export.function(entry(export), body)
        for minor in reversed(minors):
            body = export.function(minor, body)
        contents.append({"ctor": constructors[index]["name"], "nfields": len(types), "rhs": export.function(motive, body)})
    rules = large if rules is None else rules
    recursor = {"all": [identity], "isUnsafe": False, "k": singleton, "levelParams": export.parameters("u") if recursor_large else [], "name": export.name(f"{name}.rec"), "numIndices": 0, "numMinors": len(fields), "numMotives": 1, "numParams": 0, "rules": contents if rules else [], "type": kind}
    entry = {"all": [identity], "ctors": [record["name"] for record in constructors], "isRec": False, "isUnsafe": False, "levelParams": [], "name": identity, "numIndices": 0, "numNested": 0, "numParams": 0, "type": export.sort(level)}
    entry.update({flag: flag in flags for flag in FLAGS})
    entry["hasLargeElim"] = large
    export.raw({"inductive": {"ctors": constructors, "recs": [recursor], "types": [entry]}})
    return export


def proof_type(export):
    proposition = export.sort(0)
    return export.arrow(proposition, export.arrow(export.variable(0), export.variable(1)))


def proposition_type(export):
    return export.sort(0)


ETA = ("hasEta", "hasProjections")


def check_flags(suite):
    two, one, none = [[], []], [[]], []
    pair, wide = [[proof_type, proof_type]], [[proposition_type]]
    for label, export, message in (
        ("two values", family("T", 1, two, ()), None),
        ("two values without large elimination", family("T", 1, two, (), large=False), None),
        ("two values with a large recursor only", family("T", 1, two, (), large=False, recursor_large=True), "recursor universe mismatch"),
        ("two values with a small recursor only", family("T", 1, two, (), recursor_large=False), "recursor universe mismatch"),
        ("two values with forbidden rules", family("T", 1, two, (), large=False, rules=True), "recursor metadata mismatch"),
        ("two values without their rules", family("T", 1, two, (), rules=False), "recursor metadata mismatch"),
        ("two proofs", family("T", 0, two, (), large=False), None),
        ("two proofs with large elimination", family("T", 0, two, ()), "large elimination is not permitted"),
        ("no proof with large elimination", family("T", 0, none, ()), None),
        ("one proof with K", family("T", 0, one, ("isK",), singleton=True), None),
        ("one proof with eta", family("T", 0, one, ETA), None),
        ("one proof with no reason for large elimination", family("T", 0, one, ()), "large elimination is not permitted"),
        ("one proof with projections only", family("T", 0, one, ("hasProjections",)), "large elimination is not permitted"),
        ("K without large elimination", family("T", 0, one, ("isK",), large=False, singleton=True), None),
        ("K flag without a K recursor", family("T", 0, one, ("isK",)), "recursor metadata mismatch"),
        ("K recursor without a K flag", family("T", 0, one, ETA, singleton=True), "recursor metadata mismatch"),
        ("K for data", family("T", 1, one, ("isK",), singleton=True), "K is not permitted"),
        ("K for two proofs", family("T", 0, two, ("isK",), large=False), "K is not permitted"),
        ("K for no proof", family("T", 0, none, ("isK",)), "K is not permitted"),
        ("K with a field", family("T", 0, [[proof_type]], ("isK",), singleton=True), "K is not permitted"),
        ("pair of proofs", family("T", 0, pair, ETA), None),
        ("impredicative pair", family("T", 0, pair, ("isImpredicative",), large=False), None),
        ("impredicative pair with projections", family("T", 0, pair, ("isImpredicative", "hasProjections"), large=False), "projections are not permitted"),
        ("impredicative pair with large elimination", family("T", 0, pair, ("isImpredicative",)), "large elimination is not permitted"),
        ("impredicative data", family("T", 1, pair, ("isImpredicative",), large=False), "impredicative family is not a proposition"),
        ("wide proof", family("T", 0, wide, ("isImpredicative",), large=False), None),
        ("wide proof without the flag", family("T", 0, wide, (), large=False), "constructor field universe is too large"),
        ("wide data", family("T", 1, [[lambda export: export.sort(1)]], ETA), "constructor field universe is too large"),
        ("eta without projections", family("T", 1, pair, ("hasEta",)), "eta is not permitted"),
        ("projections of two constructors", family("T", 1, two, ("hasProjections",)), "projections are not permitted"),
        ("projections without a constructor", family("T", 1, none, ("hasProjections",)), "projections are not permitted"),
    ):
        suite.expect(label, export, message)
    text = change_types(fixture("format-treeIdentity"), "Tree", lambda entry: entry.update({flag: True for flag in ETA}))
    suite.expect("eta and projections of a recursive family", text, "are not permitted")
    for flag in FLAGS:
        text = change_types(fixture("format-pairEta"), "Pair", lambda entry: entry.pop(flag))
        suite.expect(f"3.2.0 family without {flag}", text, "missing field")
        text = change_types(fixture("struct-multiField"), None, lambda entry: entry.update({flag: False}))
        suite.expect(f"3.1.0 family with {flag}", text, "field of another export format")
        text = change_types(fixture("format-pairEta"), "Pair", lambda entry: entry.update({flag: 1}))
        suite.expect(f"{flag} as a number", text, "not canonical")
    text = change_types(fixture("format-pairEta"), "Pair", lambda entry: entry.update({"isReflexive": False}))
    suite.expect("3.2.0 family with isReflexive", text, "field of another export format")
    suite.expect("3.1.0 flags with a 3.2.0 header", fixture("struct-multiField").replace(OLD, NEW), "field of another export format")
    suite.expect("3.2.0 flags with a 3.1.0 header", fixture("format-pairEta").replace(NEW, OLD), "field of another export format")


def change_types(text, name, change):
    export = Export()
    lines = text.splitlines()
    for line in lines[1:]:
        export.absorb(json.loads(line))
    changed = 0
    for position, line in enumerate(lines):
        if not line.startswith('{"inductive"'):
            continue
        record = json.loads(line)
        for entry in record["inductive"]["types"]:
            if name is None or export.texts[entry["name"]] == name:
                change(entry)
                changed += 1
        lines[position] = dump(record)
    assert changed, name
    return "\n".join(lines) + "\n"


def drop_flags(name, *flags):
    return lambda text: change_types(text, name, lambda entry: entry.update({flag: False for flag in flags}))


def check_effects(suite):
    text = fixture("format-pairEta")
    suite.expect("structure eta without the flag", drop_flags("Pair", "hasEta")(text), "declaration type mismatch")
    suite.expect("projection without the flag", drop_flags("Pair", *ETA)(text), "projection of a non-structure")
    text = fixture("format-pairMajor")
    suite.expect("major eta without the flag", drop_flags("Pair", "hasEta")(text), "declaration type mismatch")
    export = family("T", 0, [[]], ETA)
    self = export.constant("T")
    export.theorem("take", export.arrow(self, self), export.function(self, export.projection("T", 0, export.variable(0))))
    suite.expect("projection out of bounds", export, "projection index out of bounds")
    for flags, message in ((ETA, None), (("hasProjections",), "declaration type mismatch")):
        export = family("U", 1, [[]], flags)
        self = export.constant("U")
        predicate = export.arrow(self, export.sort(0))
        kind = export.arrow(predicate, export.arrow(self, export.arrow(self, export.arrow(export.apply(export.variable(2), export.variable(1)), export.apply(export.variable(3), export.variable(1))))))
        value = export.function(predicate, export.function(self, export.function(self, export.function(export.apply(export.variable(2), export.variable(1)), export.variable(0)))))
        export.theorem("same", kind, value)
        suite.expect(f"unit values with {' and '.join(flags)}", export, message)


def check_quotients(suite):
    for name in ("quot-quotientLiftBeta", "audit-quotientSound"):
        text = fixture(name)
        lines = text.splitlines()
        flagged = "\n".join([lines[0].replace(OLD, NEW), *lines[1:]]) + "\n"
        suite.expect(f"{name} with its old family record", flagged, "field of another export format")
    for name in ("format-quotientLift", "format-quotientSound"):
        text = fixture(name)
        lines = text.splitlines()
        records = [json.loads(line) for line in lines]
        position = next(index for index, record in enumerate(records) if record.get("quot", {}).get("kind") == "type")
        parameter = records[position]["quot"]["levelParams"][0]
        level = next(record["il"] for record in records if record.get("param") == parameter)
        sort = next(record["ie"] for record in records[:position] if record.get("sort") == level)
        relation = records[position]["quot"]["type"]
        chain = {record["ie"]: record for record in records if "ie" in record}
        outer = chain[relation]["forallE"]
        inner = chain[outer["body"]]["forallE"]
        count = max(record["ie"] for record in records[:position] if "ie" in record) + 1
        added = [{"ie": count, "forallE": {**inner, "body": sort}}, {"ie": count + 1, "forallE": {**outer, "body": count}}]
        shifted = [shift(record, count, 2) for record in records[position:]]
        shifted[0]["quot"]["type"] = count + 1
        text = "\n".join([*lines[:position], *(dump(record) for record in added), *(dump(record) for record in shifted)]) + "\n"
        suite.expect(f"{name} with the 3.1.0 type of Quot", text, "wrong primitive signature")


def shift(record, start, amount):
    def moved(value):
        return value + amount if value >= start else value

    if "ie" in record:
        record["ie"] = moved(record["ie"])
    for tag, fields in {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"), "proj": ("struct",), "letE": ("type", "value", "body"), "opaque": ("type", "value"), "quot": ("type",), "axiom": ("type",), "thm": ("type", "value"), "def": ("type", "value")}.items():
        for field in fields:
            if tag in record:
                record[tag][field] = moved(record[tag][field])
    for group in ("ctors", "recs", "types"):
        for entry in record.get("inductive", {}).get(group, ()):
            entry["type"] = moved(entry["type"])
            for rule in entry.get("rules", ()):
                rule["rhs"] = moved(rule["rhs"])
    return record


def byte_export(left, right):
    export = Export("format-textBytes.ndjson")
    kind = export.constant("ByteArray")
    first, second = export.node({"byteArrayVal": left}), right(export) if callable(right) else export.node({"byteArrayVal": right})
    export.theorem("sampleBytes", export.apply(export.constant("Eq", 1), kind, first, second), export.apply(export.constant("Eq.refl", 1), kind, first))
    return export


def text_bytes(text):
    return lambda export: export.projection("String", 0, export.node({"strVal": text}))


def check_bytes(suite):
    suite.expect("equal bytes", byte_export("00ff10", "00ff10"))
    suite.expect("no bytes", byte_export("", ""))
    suite.expect("bytes of a text", byte_export("c3a961", text_bytes("\u00e9a")))
    suite.expect("bytes with an escape", "\n".join(byte_export("ab", "ab").lines).replace('"byteArrayVal":"ab"', '"byteArrayVal":"\\u0061b"') + "\n")
    message = "declaration type mismatch"
    suite.expect("different bytes", byte_export("00", "01"), message)
    suite.expect("bytes of different length", byte_export("00", "0000"), message)
    suite.expect("bytes of another text", byte_export("e961", text_bytes("\u00e9a")), message)
    for value in ("0", "abc", "AB", "0g", "0x00", " 00", "\u00e9"):
        suite.expect(f"byte text '{value}'", byte_export("00", value), "invalid byte array")
    export = byte_export("00", "00")
    text = "\n".join(export.lines) + "\n"
    suite.expect("bytes as a list", text.replace('"byteArrayVal":"00"', '"byteArrayVal":[0]'), "not canonical")
    alone = theorem()
    alone.definition("sample", alone.sort(1), alone.node({"byteArrayVal": "00"}))
    suite.expect("bytes without ByteArray", alone, "required constant is missing")
    old = theorem(OLD)
    old.definition("sample", old.sort(1), old.node({"byteArrayVal": "00"}))
    suite.expect("bytes in a 3.1.0 export", old, "field of another export format")


def fake_text(level, fields, value):
    export = family("String", level, fields, ETA if len(fields) == 1 else ())
    export.definition("sample", export.constant("String"), export.node({"strVal": value}))
    return export


def check_texts(suite):
    suite.expect("text without its functions", fake_text(1, [[]], "abc"), "required constant is missing")
    suite.expect("text in an empty family", fake_text(1, [], ""), "required constant is missing")
    text = fixture("format-textBytes")
    lines = text.splitlines()
    records = [json.loads(line) for line in lines]
    names = Export("format-textBytes.ndjson").texts
    position = next(index for index, record in enumerate(records) if names.get(record.get("def", {}).get("name")) == "String.utf8EncodeChar")
    constants = {}
    for record in records:
        if "const" in record:
            constants[names[record["const"]["name"]], tuple(record["const"]["us"])] = record["ie"]
    count = max(record["ie"] for record in records[:position] if "ie" in record) + 1
    added = [
        {"ie": count, "app": {"arg": constants["UInt8", ()], "fn": constants["List.nil", (0,)]}},
        {"ie": count + 1, "lam": {"binderInfo": "default", "body": count, "name": 0, "type": constants["Char", ()]}},
    ]
    assert max(constants["UInt8", ()], constants["List.nil", (0,)], constants["Char", ()]) < count
    forged = [shift(record, count, 2) for record in records[position:]]
    forged[0]["def"]["value"] = count + 1
    text = "\n".join([*lines[:position], *map(dump, added), *map(dump, forged)]) + "\n"
    suite.expect("text with a forged encoding", text, "text literal has other bytes")


def check_challenges(suite):
    def targets(version):
        export = adversary.statement_export(adversary.TARGETS)
        export.lines[0] = header(version)
        return export

    suite.expect("challenge in the same format", targets(NEW), challenge=[targets(NEW)])
    suite.expect("challenge in another format", targets(NEW), "challenge has another export format", [targets(OLD)])
    suite.expect("challenge in the newer format", targets(OLD), "challenge has another export format", [targets(NEW)])


def check_challenge_rules(suite):
    def solution(change=None):
        export = family("Choice", 1, [[], []], ())
        group = json.loads(export.lines[-1])
        if change:
            change(group["inductive"]["recs"][0]["rules"])
        export.lines[-1] = write(group)
        for target in adversary.TARGETS:
            truth = export.arrow(export.sort(0), export.arrow(export.variable(0), export.variable(1)))
            export.theorem(target, truth, export.function(export.sort(0), export.function(export.variable(0), export.variable(0))))
        return export

    message = "challenge declaration differs from the solution"
    suite.expect("challenge with equal recursor rules", solution(), challenge=[solution()])
    for label, change in (
        ("one more recursor rule", lambda rules: rules.append(rules[0])),
        ("many more recursor rules", lambda rules: rules.extend(rules * 5000)),
        ("one recursor rule less", lambda rules: rules.pop()),
        ("no recursor rules", lambda rules: rules.clear()),
        ("another order of the recursor rules", lambda rules: rules.reverse()),
    ):
        suite.expect(f"challenge with {label}", solution(), message, [solution(change)])


def definition_pair(version, second_value=None, first_value=None, first_type=None, forward=False):
    export = Export()
    export.lines = [header(version)]
    proposition = export.sort(0)
    kind = export.arrow(proposition, proposition)
    identity = export.function(proposition, export.variable(0))
    names = [export.name("first"), export.name("second")]
    if forward:
        first_value = export.constant("second")
    export.definition("first", first_type or kind, first_value or identity, all=names)
    export.definition("second", kind, second_value or export.constant("first"), all=names)
    return export


def check_definition_groups(suite):
    for version in (NEW, OLD):
        export = theorem(version)
        other = export.name("other")
        lines = "\n".join(export.lines).splitlines()
        position = next(index for index, line in enumerate(lines) if line.startswith('{"thm"'))
        lines.insert(position, lines.pop())
        text = "\n".join(lines) + "\n"
        own = json.loads(lines[position + 1] if lines[position + 1].startswith('{"thm"') else lines[position])["thm"]["name"]
        suite.expect(f"{version} definition with a second group member", text.replace(f'"all":[{own}]', f'"all":[{other},{own}]'))
        suite.expect(f"{version} definition of another group", text.replace(f'"all":[{own}]', f'"all":[{other}]'))
        suite.expect(f"{version} definition without a group", text.replace(f'"all":[{own}]', '"all":[]'), "unexpected definition group")
        suite.expect(f"{version} definition group with a repeated name", text.replace(f'"all":[{own}]', f'"all":[{own},{own}]'), "repeated name in a definition group")
        suite.expect(f"{version} mutual definitions", definition_pair(version))
        suite.expect(f"{version} mutual definition uses a later member", definition_pair(version, forward=True), "unknown constant")
        export = Export()
        export.lines = [header(version)]
        prop = export.sort(0)
        kind = export.arrow(prop, prop)
        names = [export.name("first"), export.name("second")]
        export.definition("first", kind, prop, all=names)
        export.definition("second", kind, export.constant("first"), all=names)
        suite.expect(f"{version} mutual definition with the wrong type", export, "declaration type mismatch")
        export = Export()
        export.lines = [header(version)]
        prop = export.sort(0)
        kind = export.arrow(prop, prop)
        names = [export.name("first"), export.name("second")]
        export.definition("first", kind, export.function(prop, export.variable(0)), all=names)
        export.definition("second", kind, export.apply(export.constant("first"), prop), all=names)
        suite.expect(f"{version} mutual definition uses an earlier member at the wrong type", export, "argument type mismatch")


class ParallelSuite(Suite):
    def __init__(self, kernel, jobs):
        super().__init__(kernel)
        self.pool = concurrent.futures.ThreadPoolExecutor(jobs)
        self.pending = []

    def expect(self, *arguments, **options):
        self.pending.append(self.pool.submit(super().expect, *arguments, **options))

    def finish(self):
        for case in self.pending:
            case.result()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--seeds", type=int, default=3)
    options = parser.parse_args()
    suite = ParallelSuite(options.kernel, options.jobs)
    check_versions(suite)
    check_order(suite, options.seeds)
    check_fields(suite)
    check_unknown_values(suite)
    check_flags(suite)
    check_effects(suite)
    check_quotients(suite)
    check_bytes(suite)
    check_texts(suite)
    check_challenges(suite)
    check_challenge_rules(suite)
    check_definition_groups(suite)
    suite.finish()
    for failure in sorted(suite.failures):
        print(f"FAIL {failure}")
    print(f"{len(suite.pending) - len(suite.failures)} of {len(suite.pending)} cases passed")
    return 1 if suite.failures else 0


if __name__ == "__main__":
    sys.exit(main())
