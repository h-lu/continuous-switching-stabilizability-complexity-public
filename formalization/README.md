# Lean formalization

This project formalizes 38 ordered paper results in 12 independent comparison groups. The three principal theorems A, B and C and their mathematical prerequisites are included. See the [target correspondence](TARGETS.tsv) for all exact declarations, theorem references and the basis of each local result.

## Scope and verified evidence

- All 38 proof targets have positive local evidence and their proof closures use only `propext`, `Classical.choice` and `Quot.sound`.
- The four Choice targets were locally replayed together after independent semantic review of the guard in target 17 (Theorem B). The correct statement places the condition $k\ge 2$ outside the equivalence: it does not assert a two-piece stabilization equivalence for $k=0$ or $k=1$. This agrees with the original paper. The other 37 existing proofs were preserved, and the remaining 34 historical proof records have verified source and dependency continuity.
- The current local Choice comparison and axioms checks passed. Local native kernel replay passed, including local Con-Ron, but its binary digest differs from the official pinned release; the protected comparison and official independent verification must therefore be checked separately.
- The Challenges intentionally contain placeholders. They are never imported into the Solution proof modules. There is no claim that auxiliary results outside the 38 targets have been separately certified.

The [official CI workflow](../.github/workflows/lean.yml) will check each separate group. See its actual status; registry acceptance is a separate matter.

## Reproduction

The toolchain is fixed to Lean 4.36.0 with the [locked dependencies](lake-manifest.json). From this directory, install the pinned dependencies and build the specified module, for example:

```sh
lake build +OpenSwitch.Choice.Challenge:olean +OpenSwitch.Choice.Solution:olean
sha256sum -c SHA256SUMS
```

Each group includes its comparison configuration and provenance metadata. The original Lean code and vendored Hilbert10 are licensed as described in [LICENSE](LICENSE), [NOTICE](NOTICE), [vendor license](OpenSwitch/Vendor/Hilbert10/LICENSE) and [license scope](../LICENSE-SCOPE.md).
