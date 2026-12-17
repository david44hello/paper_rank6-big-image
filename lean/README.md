# Lean proofs: identities of spectra, a five-cycle test and towers of adjoint traces in rank six

The paper's link is on the front page of this repository.

This folder proves in Lean 4, with Lean's mathematical library, selected algebraic and combinatorial steps of the paper: the identities of spectra in Lemma 3.1, Proposition 3.2, Corollary 3.3 and Proposition 4.1; the five-cycle and primitive-group tests of Sections 8.4 and 8.5, with the deduction of Theorem C(4) from the paper's reduction to these tests; and the adjoint-trace formula of Theorem D and its degree count `3^r`, given degree three at each step. They are proved from Lean's three standard axioms, with no other axiom and no cited result assumed. Two theorems take a step of the paper as an explicit hypothesis: the deduction of Theorem C(4) takes the paper's reduction to the roots of one polynomial (hypothesis `hpaper`), and the tower of Theorem D takes the cubic test over each finite intermediate field (hypothesis `supply`). The paper's main theorems, which concern automorphic representations and their Galois representations, are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 18 distinct declarations across 18 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
