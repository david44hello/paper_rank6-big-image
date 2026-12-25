# Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

This repository contains the Lean 4 formalization companion (`lean/`) for *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*.

## Summary

For regular algebraic cuspidal automorphic representations of `GL₆` over totally real and CM number fields, this formalization constructs the five foundational automorphic and Galois objects in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and proves **Theorem B** (orthogonal cusps and twisted exterior-square transfers from `GL₄`), **Theorem C(1)** (absence of lines, absence of potential lines for reducible members, and cuspidality and absence of unitary self-twists along prime-cyclic towers), **Sections 3 and 4** (binary irreducibility, Lemma 3.1, ordinary-multiplier conclusion of Proposition 3.2 in ranks 4 and 6, Corollary 3.3, quadratic self-twist conclusion of Proposition 4.1, and base-field Corollary 4.2), the **analytic exclusion tests of Section 7.1**, and all **18 algebraic and combinatorial theorems** of `Rank6BigImage` (29 mapped declarations in total, zero custom axioms).

The guide in the [`lean` folder](lean/README.md) explains the scope, the explicitly typed published external theorems, and the verification commands.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
(cd lean && lake --no-cache comparator --config=comparator.json)
```

## License

Lean 4 formalization companion and repository documentation: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
