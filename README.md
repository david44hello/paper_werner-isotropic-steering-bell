# Werner and Isotropic States Separate Quantum Steering from General-Measurement Bell Nonlocality in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026; registry link added; mathematics unchanged)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25158337](https://doi.org/10.5281/zenodo.25158337) ([v3: 10.5281/zenodo.25452019](https://doi.org/10.5281/zenodo.25452019)) | [Hexagon 2612.01720](https://hexagonmath.org/2612.01720)

## Abstract

We prove that quantum steering and Bell nonlocality under general quantum measurements (POVMs) strictly separate inside both the bipartite Werner and isotropic families in every local dimension d ≥ 2. More generally, every full-rank bipartite state on the general-measurement steering boundary whose pure local hidden-state ensembles do not concentrate excessively near hyperplanes lies strictly in the interior of the Bell-local set; compact unitary averaging yields threshold-free separation for both symmetric families without requiring prior knowledge of the unknown higher-dimensional isotropic steering thresholds. Quantitatively, explicit single-copy local hidden-variable models surpass Werner's 1989 bound 1 − 1/d in every d ≥ 3 by a uniform fraction at least 1/882 of the remaining interval [1 − 1/d, 1] for projective-versus-general measurements (and by an explicit positive margin for general measurements on both sides). We also construct a purely analytic two-qutrit projective model past 0.689, and elevate two-qubit general-measurement Bell locality from visibility 1/2 to above 0.5609. Key deductions and supporting results are verified in Lean.

## Contents

- `paper/goel_werner_steering_bell_v3.pdf` — compiled preprint PDF (`v3`, 29 pages; MD5 `cf432ba6cbae0d2c3ecf198a3afd12ab`).
- `tex/goel_werner_steering_bell_v3.tex` — standalone single-file LaTeX source with all figures inlined (compiles cleanly with `pdflatex`; MD5 `f0fd91d8e74ca3d1669e297e19cb1db7`).
- `supplement/werner_check_blind.tar.gz` — exact frozen verification archive (unchanged from version 1).
- `verification/` — the same archive unpacked: verification scripts, `SHA256SUMS`, `REPLAY.md`, and `projective/data/` including Lluís Eriksson's MIT `LICENSE` preserved verbatim.
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

Version 1 (`v1.02`, 28 pages) remains available at tag [`v1.02`](https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v1.02).

## Exact-Integer Verification Archive (`werner_check_blind.tar.gz`)

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `werner_check_blind.tar.gz` | `2,302,525` | `c147b799c39f87bf1ac90b8bd7a19debcdefa390d686699958c27171ecadad30` |

See `verification/REPLAY.md` and Appendix A of the paper for deterministic verification commands (`simplex_check.py`, `projective/plain.py`, `triangle_rational.py`, plus optional NumPy/Arb cross-checks).

## Formal Verification Companion

Key deductions and supporting results are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v2.01/lean) (Apache-2.0; zero custom axioms; checked locally with `lake comparator` using `nanoda 0.4.32` and registered on Palomar at [`PALOMAR-2026-12-18-000034`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000034&version=1)). The compared theorem gives the sharp two-branch elevation of binary qubit models to regular trines (Theorem 1.4, Sections 6.1–6.4); twelve supporting declarations cover analytical components of the other results. See `lean/README.md` and `lean/CLAIM_MAP.tsv` at that tag for the exact scope.

## Rights & Third-Party License

- `paper/` and `tex/`: Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
- `verification/projective/data/cert_q5_f12_6918.json.gz` and `verification/projective/data/LICENSE` (also inside `supplement/werner_check_blind.tar.gz`): Derived from Lluís Eriksson's publicly available polytope certificate data, distributed under the original MIT License preserved verbatim at `verification/projective/data/LICENSE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (32 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:07:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
