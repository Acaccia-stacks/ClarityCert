# ClarityCert

A Rocq formalization used to check the specification of Clarity vNEXT,
the next version of the [Clarity](https://docs.stacks.co/clarity)
smart-contract language. The specification lives in
[stx-labs/clarity-vision](https://github.com/stx-labs/clarity-vision),
included as the `clarity-vision/` submodule: the submodule commit is the
exact spec revision the formalization is written against.

## Status

Early work, against spec revision 0231da2. Every module in `theories/`
exists and builds, but most hold only a header citing the spec sections
they will cover. Written so far:

| Module | Content |
|--------|---------|
| `Common/Base.v` | Shared Stdlib imports; boolean refinement types |
| `Common/Limits.v` | Language limits (2.8) |
| `Syntax/Lexical.v` | Contract names; the `string-ascii` character set and Unicode scalar values |
| `Syntax/Principals.v` | Standard and contract principals, contract and trait identifiers, with their rules built in; decidable equality |
| `Syntax/Types.v` | Sizes; the type grammar with its induction principle; decidable equality on types; sequence kinds and element types; structural predicates (variables, traits, contract literals, sorted tuple fields); storable and interface types; static reference kinds; interface function kinds; trait definitions |
| `Syntax/Values.v` | 128-bit integers; string characters; values with their induction principle; values of a type, as a relation with its decision procedure |
| `Syntax/Ast.v` | The abstract syntax of Part S of the grammar: source types; literals; expressions with their induction principle; definitions; contracts |
| `Typing/Elaborate.v` | Deployer-relative contracts; the values of literals; the elaboration of source types: aliases, static sizes, trait identifiers, each naming a trait of this contract or one the host has from another contract's `abi.types`, type and size variables, sorted tuple fields, every error reported; elaborated types have sorted tuples, and a variable only where the source names an unresolved name; trait definitions, elaborated and checked, and proved well formed; aliases, elaborated in dependency order, with cycles found exactly and a result for every alias |
| `Typing/Subtyping.v` | Sub-traits and equivalent traits; the subtyping relation as the spec defines it, and its decision procedure; the join of a set of types as a relation, an upper bound, and as a function proved equivalent to it, depending only on the members of the set; the meet relation as the rules of 2.3.2, and its decision procedure; a set with a closed upper bound has a join; meet is sound: two closed types with a common subtype that does not mention `never` meet; meet and the join agree on types with no principal-like type inside; a weak order, subtyping with the principal-like types in one class, which keeps shapes |
| `Primitives/Signatures.v` | The signature language: kind variables, size arithmetic, size and type parameters, conditions, a result type stated, for a primitive, or inferred per instance, for a contract function; the 71 primitives by section, with their names, counted as in 3.11; decidable equality on signatures; the signatures of every primitive, checked to have sorted tuples and every variable fixed by a parameter; a signature type for the contract-literal type, which no definition's parameter has but an instance's function parameter can |
| `Typing/Instantiation.v` | Substitutions over type, size and kind variables, and their application to signature types, with size arithmetic evaluated; instantiations of a candidate for the value, size, type and rest arguments of a call, and for reference arguments: identical storage types, events bounded from above, function arguments taken at one definition, at its least instantiation; the least instantiation, with type variables at the join of their lower bounds, size variables at the largest of them, and the type and size variables of function results at a joint capped fixpoint, folds included, and when a candidate admits a call; overload resolution: one candidate and one definition per function argument, or a type error, an arity mismatch, or an ambiguity |
| `Typing/InstantiationDecide.v` | The decision procedure for instantiation, in progress: the lower bounds of each variable, computed from the arguments, and their join, for type and kind variables, proved equal to the relations'; whether a substitution is an instantiation for value, size, type and rest arguments, decided; the least instantiation for those arguments, computed, sound, and complete for signatures whose parameter types have only numerals and variables as sizes, which every primitive's have; that least instantiation is unique on the definition's variables; whether a substitution is an instantiation, reference arguments included, decided, with a function argument's definition taken at its computed least instantiation |
| `Typing/LeastDecide.v` | The decision procedure for the least instantiation: the values size and type arguments, storage and token references, and event references fix, computed, and proved to be what every instantiation gives; the lower bounds function arguments' results give, computed and proved equal to the relation's; the joint fixpoint of the variables of function results, computed up to the step limit, sound and complete; the least instantiation computed from fixed values, joins of the value lower bounds and the joint fixpoint, and proved sound and complete: a candidate admits a call exactly when it finds an instantiation; the least instantiation is unique on the signature's variables |
| `Typing/ResolveDecide.v` | The decision procedure for overload resolution: a candidate's split of the call into fixed arguments and rest arguments or a spread, and every choice of a definition for the function arguments, computed and proved equal to the relation's; the pairs of a candidate and a choice that admit the call, with the least instantiation found for each, and the outcome read off them, proved one the relation gives; any two outcomes the relation gives agree, so every one agrees with the computed one; the premises hold of every primitive, as a candidate and as a function argument |
| `Typing/Typing.v` | Typing, in progress: the signature of a contract function, built from its elaborated parameter types, with its result inferred per instance; it meets the premises of the decision procedures, so they hold of every call, whether its candidates and function arguments are primitives or contract functions; the typing context of an instance body: each name in scope a value, a storage definition, a token, an event or a function, bound without shadowing, and a call's candidates, a function of the context or the primitive of that name; the rules of the base forms: literals, `some`/`ok`/`err`, `list`, tuples, `get` and `merge`, with tuple types kept sorted; the rule of calls: arguments as written, resolution by `resolveb`, and the instance's result type, with `concat`'s exact rest sum, a spread of type `never` summing to 0, a contract function's instance taken with its number of rest arguments, and the body errors of function arguments' instances reported at the call; the rules of `match`, `and`/`or` and `return`; the rules of bodies, with intermediate responses handled, of `let` and `begin`, binding no name in scope or reserved, and of `as`; the rules of `contract-call?` and `contract-call-raw?`, against the target's declarations from the host or its trait, with no call into the current contract; the rules of `as-contract?` and `restrict-assets?`: allowance arguments by the table of 2.5.9, storable identifiers, and the allowance limit; the dedicated primitive forms, calls with a size or type argument: size terms resolved, with `int-as-size`, `non-static-size` and `size-out-of-range`, and the storable type of `from-consensus-buff?`; the size limits: value or intermediate by position, and the type depth limit; typing an expression, `type_expr`, which applies each form's rule to its operands' types, gathers the errors of every operand and the types of `return`s, and stops in the scope of a name it cannot bind, with an example for each expression form and each error it reports; result type inference: the lub of the body's type and the `return`s' operand types, a `response` for `define-public`, under the value size and depth limits; each rule reports its errors with their compile-error classes, at least one whenever it rejects |
| `Typing/Reports.v` | Typing reports every rejection: an expression typed in a context of the contract's functions and function parameters has a type or an error (`type_expr_reports`), given that every contract function's instance has an outcome, which the contract's construction of it will prove. A rule's rejection carries an error by its type; a form skips its rule only when an operand has no type, whose error is reported; and a call always has an outcome, since the instantiation resolution picks assigns every variable of a primitive's stated result, and `concat`'s rest sum is defined for every rest argument or spread its `S[M]` accepts |
| `Typing/Instance.v` | The instances of a contract function, in progress: the context an instance body is typed in, with the substitution applied to every parameter type; value parameters and the rest parameter, a list of the number of rest arguments, under the value size and depth limits; reference parameters by their kind's types, a function parameter as one stated signature of its instance types, the contract-literal type included; size variables standing for their sizes; a parameter that rebinds a name in scope or a primitive's is `rebound-name`; typing an instance: its body typed in that context as a function body, with the types written in it under the substitution, and its result type inferred, its errors those of its parameters, body and result; an instance has an outcome when every instance its body calls has one (`instance_typed_defined`), the step of the induction over the definition graph that will prove the contract's `def_result` always has one |

Next: typing of expressions and definitions, which provides the properties of result type inference (2.6.4) the decision procedures assume. The type depth function waits on clarity-vision#60. No metatheorem is stated yet.

Open spec findings are listed in `docs/findings.md`.

## Layout

```
clarity-vision/        The specification (git submodule, pinned revision)
theories/              Rocq sources (logical root: ClarityCert)
  Common/                Shared Rocq imports; language limits
  Syntax/                Lexical rules, principals, types, values, abstract syntax
  Host/                  Abstract chain ABI: crypto, value layer, host functions
  Typing/                Elaboration, subtyping, instantiation, macro expansion, typing, static checks
  Primitives/            Signatures and semantics of the 71 core primitives
  Semantics/             Execution state, allowances, evaluation
  Std/                   The standard library prelude (as Clarity AST) and its properties
  Metatheory/            Type safety, termination, determinism, read-only safety
  Conformance/           Concrete contracts with expected outcomes
docs/motivation.md     Why formalize the spec, the Rocq/Rust plan, and its benefits
docs/design.md         How the Rocq development and its interface with Rust are designed
docs/findings.md       Issues found in the specification
flake.nix              Nix toolchain (Rocq 9.3 + Stdlib), package and checks
_RocqProject           Build configuration (file list, load paths)
Makefile               Wrapper around `rocq makefile`
```

When adding a `.v` file, also list it in `_RocqProject`.

## Spec ↔ Rocq mapping

Section numbers refer to the chapters in `clarity-vision/spec/`. The two
chain ABI documents are at the root of `clarity-vision/`.

| Spec section | Rocq module |
|--------------|-------------|
| 1 Design principles (P1–P8) | `Metatheory/*` (the properties they promise) |
| 2.2 Lexical structure, keywords and reserved names | `Syntax/Lexical.v`, `Typing/StaticChecks.v` |
| 2.3.1, 2.3.4–2.3.7 Types, storable/interface types, variables, aliases, reference kinds | `Syntax/Types.v`, `Typing/Elaborate.v` |
| 2.3.2 Subtyping, equivalent traits and lub | `Typing/Subtyping.v` |
| 2.3.3 The `never` type | `Syntax/Types.v`, `Typing/Typing.v` |
| 2.4.0 Version declaration | `Syntax/Ast.v`, `Typing/StaticChecks.v` |
| 2.4.1–2.4.2 Definitions, top-level expressions; 2.5 Expression forms | `Syntax/Ast.v`, `Typing/Typing.v` |
| 2.4 One namespace; 2.4.2 Deploy order; 2.4.3 Acyclic definition graph; 2.4.5 Prelude names; 2.5.2 No shadowing | `Typing/StaticChecks.v` |
| 2.4.4 Contract interface | `Host/Abi.v` |
| 2.5.9 Context scoping and allowances | `Semantics/Allowances.v`, `Semantics/Eval.v` |
| 2.6.1 Visibility (every public invocation rolls back on `err`) | `Semantics/Eval.v` |
| 2.6.2 Instantiation and overload resolution; overloads do not overlap | `Typing/Instantiation.v`, `Typing/InstantiationDecide.v`, `Typing/LeastDecide.v`, `Typing/ResolveDecide.v`, `Typing/StaticChecks.v` |
| 2.6.3 Macros | `Typing/Macros.v` |
| 2.6.4 Result type inference; 2.6.5 Rest parameters | `Typing/Typing.v`, `Typing/Instantiation.v` |
| 2.7 Dynamic semantics | `Semantics/State.v`, `Semantics/Eval.v` |
| 2.7.4 Read-only enforcement | `Typing/StaticChecks.v`, `Metatheory/ReadOnly.v` |
| 2.8 Limits | `Common/Limits.v` |
| 2.9, 3.12, 5.8 Open questions | none until decided |
| 3 Primitive signatures | `Primitives/Signatures.v` |
| 3.1–3.2 Arithmetic, comparison | `Primitives/Arith.v` |
| 3.3 Sequences | `Primitives/Sequences.v` |
| 3.4 Conversions, serialization, Bitcoin transaction parsing | `Primitives/Conversions.v` |
| 3.5 Principals | `Primitives/Principals.v` |
| 3.6 Cryptography | `Primitives/Crypto.v`, `Host/Crypto.v` |
| 3.7 Storage | `Primitives/Storage.v` |
| 3.8 Assets | `Primitives/Assets.v` |
| 3.9 Transaction and chain context | `Primitives/Context.v`, `Host/Interface.v` |
| 3.10 Events and control | `Primitives/Control.v` |
| 4 Standard library, `std/prelude.clar` | `Std/Prelude.v`, `Std/Properties.v` |
| 5 Grammar, `grammar/clarity.ebnf`: tokens and layout (Part L, T1–T4, W1), lexical checks (LX1–LX7) | `Syntax/Lexical.v` |
| 5 Grammar: forms (Part S); 5.4 what it leaves to the type checker (C1–C19) | `Syntax/Ast.v`, `Typing/StaticChecks.v`, `Typing/Typing.v` |
| `08-value-interpretation.md` (chain ABI, value layer) | `Host/Abi.v` (abstract) |
| `07-chain-abi.md` 2.1–2.2 (contract names, principals) | `Syntax/Lexical.v`, `Syntax/Principals.v` |
| `07-chain-abi.md` (chain ABI, runtime layer) | `Host/Interface.v` (abstract) |

## Working with the specification

The build does not need the spec, but reading it alongside the proofs
does. Clone with the submodule:

```sh
git clone --recurse-submodules <this repo>
# or, in an existing clone:
git submodule update --init
```

### Moving to a newer spec revision

```sh
git -C clarity-vision fetch
git -C clarity-vision log --oneline HEAD..origin/main -- spec/   # what changed
git -C clarity-vision diff HEAD origin/main -- spec/
git -C clarity-vision checkout origin/main
```

Then update the modules affected by the diff (the mapping table above,
and the spec sections cited in each module header), check that `make`
passes, and commit the submodule bump **together with** the Rocq changes,
so every commit pairs proofs with the spec revision they are about.
`git diff --submodule=diff` shows the spec changes inside that commit.

Problems found in the spec go to `docs/findings.md` and upstream to
clarity-vision.

## Requirements

| Tool              | Version |
|-------------------|---------|
| Rocq (rocq-core)  | 9.3.0   |
| Rocq Stdlib       | 9.2.0   |
| GNU make          | any     |

Nix is the reference setup: these versions are pinned exactly in
`flake.nix` (`versions`) and in `flake.lock`. Without Nix, use opam
with the same versions.

## Building with Nix

Requires Nix with flakes enabled
(`experimental-features = nix-command flakes` in `nix.conf`).

```sh
nix build          # compile every proof in a sandbox (output in ./result)
nix flake check    # same, as a pass/fail check (use this in CI)
```

For day-to-day development, enter the dev shell, which provides `rocq`,
the Stdlib, `make` and `nixfmt`:

```sh
nix develop        # or, with direnv installed: direnv allow
make               # compile all theories
```

## Building without Nix (opam)

Install [opam](https://opam.ocaml.org/doc/Install.html), then create a
dedicated switch with the pinned versions:

```sh
opam init                                   # first time only
opam switch create clarity-cert 5.5.1      # OCaml >= 5.3 recommended
eval $(opam env --switch=clarity-cert)
opam install rocq-core.9.3.0 rocq-stdlib.9.2.0
```

Pin them so later `opam upgrade`s do not move them:

```sh
opam pin add rocq-core 9.3.0 --no-action
opam pin add rocq-stdlib 9.2.0 --no-action
```

Then, from the repository root (with the switch active):

```sh
make
```

## Make targets

| Command     | Effect                                    |
|-------------|-------------------------------------------|
| `make`      | Compile all theories                      |
| `make html` | Generate HTML documentation in `html/`    |
| `make validate` | Re-check compiled files with `rocqchk` and list the axioms used |
| `make clean`| Remove all build artifacts                |

`make` runs `rocq makefile` on `_RocqProject` to generate
`Makefile.rocq`, then builds with it. When you add a `.v` file, list it
in `_RocqProject`.

## Editor support (VS Code / VSCodium)

Interactive proof development uses
[VsRocq](https://github.com/rocq-prover/vsrocq), which has two parts
that must have the same version (2.5.0 is the first to support
Rocq 9.3):

- the editor extension `rocq-prover.vsrocq` (VS Code Marketplace or
  Open VSX);
- the language server `vsrocqtop`, built against the same Rocq as the
  project.

**With opam:** `opam install vsrocq-language-server.2.5.0` in the
`clarity-cert` switch, install the extension, and start the editor from
a shell where `eval $(opam env --switch=clarity-cert)` has been run (or
set `vsrocq.path` to the switch's `bin/vsrocqtop`).

**With Nix:** nixpkgs does not yet package a language server for
Rocq 9.3, so editor setup is left to each developer. The server must be
built against the project's pinned toolchain, which this flake exposes as
`legacyPackages.<system>.rocqPackages`. Point the extension at the
resulting binary with the `vsrocq.path` setting.

The language server reads `_RocqProject`, so the `ClarityCert` load
path is set up automatically. It does not compile dependencies: run `make`
before opening a file, and again after changing a module that other files
import. Otherwise the editor reports `Unable to locate library ... with
prefix ClarityCert` (no `.vo` yet) or an inconsistent-assumptions error
(stale `.vo`).

## Updating the toolchain

1. `nix flake update` to move nixpkgs.
2. Change `versions` in `flake.nix` (and `rocqPackages_9_X` for a new
   minor release).
3. Update the version table above and the opam commands.
4. Check that a VsRocq release supports the new Rocq version.
