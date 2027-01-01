# Mutual definitions

This note is the design for checking the mutual definition groups in the
`cslib`, `mathlib`, `cedar` and `con-leche` exports. It is not an
implementation.

The Lean kernel does not check a safe mutual block. The elaborator compiles
structural recursion and well-founded recursion into ordinary definitions,
using recursors and `WellFounded.fix`. The kernel then checks each compiled
definition on its own. `lean4export` writes that compiled environment. A
checker that waits for a kernel mutual block will reject exports that Lean
already accepted.

## What the export writes

Formats 3.1.0 and 3.2.0 use the same declaration records. A definition,
theorem or opaque value is one NDJSON object. The field `all` is the list of
names in the mutual block that produced the constant. A definition that was
not in a mutual block has `all` equal to its own name.

`lean4export` does not write one record for the whole block. It writes one
record for each constant, after the constants that the record uses. Members of
one block can therefore be far apart in the file. Each member repeats the same
`all` list.

The Lean structure `DefinitionVal` says that `all` is the list of declarations
in the same mutual block, including the declaration itself. It also says that
the kernel does not use this field. The field records the block that the user
wrote. Auxiliary declarations added by the elaborator are not members of that
list.

### First rejected declaration in each corpus

lanoda currently stops while loading these four exports. The message is
`unsupported mutual definition`. The declaration number in that message is 0,
because checking has not started.

| Corpus | Format | Line | Declaration | `all` |
|---|---|---:|---|---|
| `cedar` | 3.1.0 | 790693 | `Cedar.Spec.decValue` | `Cedar.Spec.decValue`, `_private.Cedar.Spec.Value.0.Cedar.Spec.decProdAttrValueList`, `_private.Cedar.Spec.Value.0.Cedar.Spec.decValueList` |
| `con-leche` | 3.1.0 | 662334 | `ConLeche.Frontend.skipValue` | `ConLeche.Frontend.skipValue` and six other `skip` functions |
| `cslib` | 3.2.0 | 7482215 | `Option.recOn._@.Mathlib.Util.CompileInductive.3128836237._hygCtx._hyg.5` | `Option.recOn` |
| `mathlib` | 3.2.0 | 17353126 | the same auxiliary `Option.recOn` | `Option.recOn` |

`cedar` and `con-leche` stop on a real mutual group. The declaration is safe.
Its value does not mention the other names in `all`. In `cedar`, the two
private names in that `all` list are never declared, and no exported constant
refers to them. In `con-leche`, the other six functions are declared much
later, each with the same `all` list. The first function can be checked before
those later records exist.

`cslib` and `mathlib` do not stop on their first mutual group. Format 3.2.0
already accepts a longer `all` list when the declaration name is in the list.
The first mutual group in both files is the opaque value
`Lean.Syntax.getHeadInfo?`, whose `all` list also names
`Lean.Syntax.getHeadInfo?.loop`. That record loads. The loader then stops on
an auxiliary abbreviation whose name is not in `all`. The preceding record is
`Option.recOn`, and `all` names only `Option.recOn`. This is the auxiliary
case above, not a mutual block.

The first mutual groups of `cslib` and `mathlib` are still part of the work.
They load today only because the 3.2.0 test asks whether the name occurs in
`all`. Checking them as ordinary definitions is correct only if every
constant in the value is already declared.

## How Lean checks the compiled definitions

`environment::add_definition` checks the type, checks the value, and compares
the inferred type of the value with the declared type. It then adds the
constant. A safe definition cannot use a constant that is not already in the
environment.

`environment::add_mutual` is a different declaration. It rejects a safe block:
"invalid mutual definition, declaration is not tagged as unsafe/partial".
When the block is unsafe or partial, the kernel adds every type first and then
checks every value against those types. The arena exports contain safe
declarations only. lanoda already refuses `unsafe` and `partial`.

So the kernel path for these exports is the ordinary definition path:

1. Check the type in the environment that contains only earlier constants.
2. Check the value in that same environment.
3. Compare the type of the value with the declared type.
4. Add the constant, so later declarations can use it.

There is no second pass that installs the types of a mutual group before the
values. That pass belongs to the unsafe and partial mutual declaration, which
these exports do not contain.

The `all` field does not change this order. Two members of one block are
checked separately. The later member may use the earlier member. The earlier
member may not use the later member, because that constant is not declared
yet.

## What lanoda does now

`kernel/load.lsh` reads `all` for definitions, theorems and opaque values.
`expect_self_group` then applies two rules:

- In format 3.1.0, `all` must be exactly the declaration name.
- In format 3.2.0, the declaration name must occur somewhere in `all`.

The first rule rejects `cedar` and `con-leche`. The second rule rejects the
auxiliary `Option.recOn` in `cslib` and `mathlib`.

After loading, `kernel/verify.lsh` checks each definition with `check_value`.
`kernel/check.lsh` rejects a constant that is not yet visible. A reference to
a later declaration already fails as `unknown constant`. That rule is the
soundness condition. It does not depend on `all`.

Mutual inductive families are a different case. `kernel/inductive.lsh` already
checks those groups. This note does not change them.

## Kernel files

| File | Change |
|---|---|
| `kernel/load.lsh` | Accept the `all` lists that `lean4export` writes. Keep rejecting an empty list, a repeated name, and a name that is not a declared name index. |
| `kernel/verify.lsh` | No new checking pass. Each definition stays one declaration, checked in export order. |
| `kernel/check.lsh` | No change to inference. `unknown constant` remains the rejection for a reference to a later member. |
| `docs/export-format.md` | Record the `all` rule for both formats. |
| `docs/compiled-kernel.md` | Say that a mutual definition group is checked as separate compiled definitions. |
| `scripts/test-export-format.py` | The 3.1.0 test currently expects a second group member to be rejected. That expectation changes. |
| `scripts/test-kernel-adversary.py` | The case "definition group with two names" currently expects `unsupported mutual definition`. |

`kernel/inductive.lsh` stays as it is.

## Soundness risks

The kernel does not use `all`. A wrong `all` list must not make an ill-typed
value pass. The check of the type and the value is the only acceptance
condition.

These cases must stay rejected:

- A value refers to a constant that this export has not declared yet,
  including a later member of the same `all` list.
- A value refers to an earlier member, but the value does not have the
  declared type.
- A member of the group has a type that is not a sort.
- The export repeats a declaration name.
- `all` is empty, or it repeats a name.

These cases must not be rejected merely because of `all`:

- `all` has several names, and the declaration name is one of them.
- `all` names a private member that the export never declares, and no value
  refers to that name.
- An auxiliary declaration has a name that is not in `all`. The Mathlib
  `compile_inductive` abbreviations are this case. The kernel still checks
  the type and the value.

A positive fixture is not enough. A mutual group whose first value has the
wrong type must reject, even if a later member would have been well typed.
A mutual group whose first value refers to the second member must reject,
because the second member is not declared yet.

## Tests

Positive fixtures, which must check:

- Two safe definitions with the same two-name `all` list. The second value
  uses the first. Both values have the declared types.
- The same pair in format 3.1.0 and in format 3.2.0.
- One definition whose `all` list names a second name that the export never
  declares, and whose value does not use that name.
- One auxiliary definition whose name is absent from `all`, with a value that
  has the declared type.

Negative fixtures, which must reject:

- The first value of a two-name group has a type different from its declared
  type.
- The first value refers to the second name before that name is declared.
- The second value uses the first name at the wrong type.
- `all` is empty.
- `all` repeats a name.
- A 3.1.0 export and a 3.2.0 export both reject the same ill-typed group.

The existing forged and `bad-prelude` exports must still reject. After the
loader change, the four corpora must be run again. The next rejection, if
there is one, is a separate defect. This design does not assume that accepting
`all` is enough for those exports to score.

## Reviewable pull requests

1. Loader and format tests. Accept the `all` lists described above, in both
   formats. Update the format tests that currently require a one-name list.
   Add the positive and negative fixtures. Do not change inference.
2. Corpus check. Run `cedar`, `con-leche`, `cslib` and `mathlib` with the new
   loader. Fix only a defect that the new loader exposes in declaration
   checking. If a corpus fails for another reason, record that reason and
   stop.
3. Arena run. After the preceding pull requests are reviewed and merged, run
   the 513-test harness and write the v6 results. Do not open a pull request
   on `leanprover/lean-kernel-arena`.

The first pull request is the loader change. The corpus run is separate so
that a later failure is not mixed into the loader review.
