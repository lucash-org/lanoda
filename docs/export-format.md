# Lean export formats 3.1.0 and 3.2.0

`lean4export` writes a Lean environment as NDJSON. Each line is one JSON
object. The first line is the header. This document gives the differences
between format 3.1.0 and format 3.2.0, and the rules that lanoda uses to read
the two formats.

## Sources

- The `lean4export` repository describes format 3.1.0 in `format_ndjson.md`.
- Lean contains the exporter from version 4.38.0-rc1. The exporter of that
  version writes format 3.2.0. Lean pull requests 16595 and 16917 made the
  change.
- The Lean Kernel Arena has 71 static files in format 3.2.0 and 5 static files
  in format 3.1.0. The arena also makes exports with `lean4export`.

## Header

The layout of the header is the same in the two formats. Only
`meta.format.version` selects the format.

```json
{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"...","version":"4.38.0-rc1"}}}
```

Do not use `meta.exporter` to select the format. Some arena files have the
format version 3.2.0 and the exporter version 3.1.0. Other files have a
different exporter name, because a person wrote them.

## Differences

| Item | 3.1.0 | 3.2.0 |
|---|---|---|
| `isReflexive` in `inductive.types` | Present | Absent |
| Five flags in `inductive.types` | Absent | Present |
| Byte array literal | Absent | `byteArrayVal` |
| `rules` of a recursor without large elimination | One rule for each constructor | Empty |
| Sort of `Quot.{u}` | `Sort u` | `Sort (max 1 u)` |

All other records have the same fields in the two formats.

### Flags of an inductive type

Format 3.2.0 adds five booleans to each object in `inductive.types`:

```json
{"all":[1],"ctors":[2],"hasEta":true,"hasLargeElim":true,"hasProjections":true,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}
```

In format 3.1.0, the kernel calculates these properties. In format 3.2.0, the
flags are part of the declaration. A checker must make sure that each flag is
permitted. It must not replace a flag with a calculated value, because a
declaration can have fewer properties than the kernel permits.

| Flag | Permitted if | Effect |
|---|---|---|
| `isImpredicative` | The result sort is always `Prop`. All types of the group agree. | The fields can be in any universe. Without the flag, each field universe is at most the result universe, also in `Prop`. |
| `hasLargeElim` | The type is not impredicative. All types of the group agree. The result sort is never `Prop`, or the conditions below apply. | The recursor eliminates into each sort and has rules. |
| `isK` | The group has one type. The result sort is always `Prop`. The type has one constructor, and the constructor has no fields. | The field `k` of the recursor is true. |
| `hasProjections` | The type has one constructor and no indices. It is not impredicative. | A `proj` expression can use the type. |
| `hasEta` | The type has `hasProjections`. The group is not recursive. | Structure eta applies to the type. |

If the result sort can be `Prop`, `hasLargeElim` also needs these conditions:

- The group has one type, and the type has no nested occurrence.
- The type has no constructor, or it has one constructor and also `isK` or
  `hasEta`.

A recursor without large elimination eliminates only into `Prop`. It has no
additional universe parameter and no rules. This is also correct for a type
that is not in `Prop`.

Lean translates a nested type to a mutual group with auxiliary types. An
auxiliary type gets these flags:

- `isImpredicative` and `hasLargeElim` come from the first type of the group.
- `isK` and `hasProjections` come from the container.
- `hasEta` is false.

### Byte array literals

Format 3.2.0 adds one expression record:

```json
{"byteArrayVal":"00ff10","ie":7}
```

The text has two lowercase hexadecimal digits for each byte. The empty text is
the empty byte array. The type of the literal is `ByteArray`.

An export that contains a byte array literal also contains `ByteArray` and
`UInt8.ofNat`. An export that contains a text literal contains `String`,
`ByteArray` and `UInt8.ofNat`.

### Quotients

Lean pull request 15023 changed the type of `Quot`. A quotient of a
proposition is now a type, not a proposition. `Quot.sound` thus uses `Eq` at
the level `max 1 u`.

## Rules that do not depend on the format

- The order of the fields in an object has no meaning. The arena files use many
  different orders.
- Insignificant JSON whitespace may appear between tokens. RFC 8259 names four
  bytes: space, tab, line feed and carriage return. A space after a colon is
  valid. Whitespace inside a string is part of the string.
- A JSON text can contain escapes. The version `"\u0033.2.0"` is the same as
  `"3.2.0"`.
- An object must not contain the same field two times.
- Each record has one payload, for example `app` or `thm`. A name, a level or
  an expression also has one index (`in`, `il` or `ie`).
- Each index starts at the next free number and is in sequence.

## What lanoda accepts

lanoda accepts the format versions `3.1.0` and `3.2.0`. It refuses each other
version. A new version can change the kernel rules, as 3.2.0 did. Thus it is
not safe to read version 3.3.0 or 4.0.0 as an older version.

lanoda reads the fields in any order. It ignores an unknown field in a record,
but only if the value is correct JSON. It also ignores an unknown field in a
3.2.0 header. It refuses:

- a record without a known payload, or with two payloads
- a missing field
- a field with a value of the wrong type
- a flag that belongs to the other format version
- a flag that the rules above do not permit
- a proof that needs a property that the flags do not give
- text that is not valid UTF-8
- a recursor with a name that does not agree with its type
- a recursor with a type that does not agree with its family
- a definition, theorem or opaque value whose `all` list is empty or repeats a name.

The kernel does not use `all` when it checks a definition. The list may name
several declarations, and an auxiliary declaration may have a name that is not
in the list. A value may use only constants that the export has already
declared.

lanoda is stricter than Lean in these cases. `lean4export` does not write them:

- The type of `Quot` must use `max 1 u`. lanoda refuses `max u 1`.
- A text literal in a 3.2.0 file needs a `ByteArray` with the flag `hasEta`.

The two checkers have these differences:

| Item | Compiled kernel | Interpreted checker |
|---|---|---|
| Spaces between the JSON tokens | Permitted | Permitted |
| Repeated field in one object | Refused | The last value applies |
| Escape in a field name | Refused | Permitted |
| Escape in a fixed value, for example `"safe"` or `"default"` | Refused | Permitted |
| More than 256 unknown fields in the objects that contain each other | Refused | Permitted |
| `isRec` or `isReflexive` is absent in a known 3.1.0 family, for example `Nat` | Refused | Permitted, because the family is fixed |
| Unknown field in a 3.1.0 header | Refused at each level | Refused at the top level |
| Flags that are permitted, but not equal to the calculated flags | Accepted | Refused as unsupported |
| `byteArrayVal` | Accepted | Refused as unsupported |
