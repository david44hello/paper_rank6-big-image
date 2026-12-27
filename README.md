# Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/OLUAD.LXNNZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679729  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327604

## Abstract

For every regular algebraic polarized cuspidal automorphic representation of GL₆ over ℚ or an imaginary quadratic field, I prove that every attached Galois representation at an odd prime is irreducible; at p = 2 the conclusion follows from a known modularity theorem at the prime 2. Over totally real and CM fields, every member is irreducible for orthogonal cusps whose discriminant is trivial or cuts out a totally real or CM extension, including all exterior-square transfers from GL₄. For an arbitrary cusp no member contains a line; without ordinary essential self-duality the constituent dimensions are independent of the coefficient prime; and a single good polynomial whose Galois group on its six roots contains a five-cycle or acts primitively forces irreducibility at every prime. Finally, if some member of a polarized cusp were reducible, it would contain a plane whose adjoint Frobenius traces generate a field of infinite degree over ℚ.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_rank6-big-image/tree/main/lean

## Contents

- `paper/rank6_big_image_v2.pdf`: the paper (v2, 28 pages).
- `paper/rank6_big_image_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:55:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
