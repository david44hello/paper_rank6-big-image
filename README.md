# Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*.

This paper is Part I of a three-paper series with *One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six* (Part II) and *Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)* (Part III).

## Summary

For every regular algebraic polarized cuspidal automorphic representation of `GL₆` over `ℚ` or an imaginary quadratic field, every attached Galois representation at an odd prime is proved irreducible, and at `p = 2` the conclusion follows from a known modularity theorem at the prime `2`. Over totally real and CM fields, every member is irreducible for orthogonal cusps whose discriminant is trivial or cuts out a totally real or CM extension, including all exterior-square transfers from `GL₄`. For an arbitrary cusp no member contains a line; without ordinary essential self-duality the constituent dimensions are independent of the coefficient prime; a single good polynomial whose Galois group on its six roots contains a five-cycle or acts primitively forces irreducibility at every prime; and if some member of a polarized cusp were reducible, it would contain a plane whose adjoint Frobenius traces generate a field of infinite degree over `ℚ`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/rank6_big_image_v1.pdf` | Frozen `v1` manuscript PDF (28 pages) |
| `paper/rank6_big_image.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`18` mapped declarations across `10` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`18` mapped declarations across `18` mapped rows of `25` total rows: `16` unconditional + `2` conditional on paper reductions, `0` custom axioms, `0` cited axioms; automorphic and Galois-representation theorems remain in paper):** Selected algebraic and combinatorial steps are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`: the identities of spectra in Lemma 3.1, Proposition 3.2, Corollary 3.3, and `(4.1)`; the five-cycle and primitive-group tests of Sections 8.4 and 8.5 and, given the reduction in Sections 2.4, 7.3, and 8.3 and Theorem C(3), the deduction of Theorem C(4); and the adjoint-trace formula of Theorem D with its degree count, given the cubic test of Sections 10.2 and 10.3. The results about automorphic representations and their attached Galois representations are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
