# Werner and Isotropic States Separate Quantum Steering from General-Measurement Bell Nonlocality in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/IOWZV.NUWAC  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25551204  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25158337  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01720

## Abstract

We prove that quantum steering and Bell nonlocality under general quantum measurements (POVMs) strictly separate inside both the bipartite Werner and isotropic families in every local dimension d ≥ 2. More generally, every full-rank bipartite state on the general-measurement steering boundary whose pure local hidden-state ensembles do not concentrate excessively near hyperplanes lies strictly in the interior of the Bell-local set; compact unitary averaging yields threshold-free separation for both symmetric families without requiring prior knowledge of the unknown higher-dimensional isotropic steering thresholds. Quantitatively, explicit single-copy local hidden-variable models surpass Werner's 1989 bound 1 − 1/d in every d ≥ 3 by a uniform fraction at least 1/882 of the remaining interval [1 − 1/d, 1] for projective-versus-general measurements (and by an explicit positive margin for general measurements on both sides). We also construct a purely analytic two-qutrit projective model past 0.689, and elevate two-qubit general-measurement Bell locality from visibility 1/2 to above 0.5609.

## Contents

- `paper/werner_isotropic_steering_bell_v4.pdf` — preprint PDF (`v4`, 28 pages).
- `tex/werner_isotropic_steering_bell_v4.tex` — LaTeX source (`v4`).
- `supplement/werner_check_blind.tar.gz` — exact frozen verification archive (unchanged from version 1).
- `verification/` — the same archive unpacked: verification scripts, `SHA256SUMS`, `REPLAY.md`, and `projective/data/` including Lluís Eriksson's MIT `LICENSE` preserved verbatim.
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

Version 1 (`v1.02`, 28 pages) remains available at tag [`v1.02`](https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v1.02).

## Exact-Integer Verification Archive (`werner_check_blind.tar.gz`)

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `werner_check_blind.tar.gz` | `2,302,525` | `c147b799c39f87bf1ac90b8bd7a19debcdefa390d686699958c27171ecadad30` |

See `verification/REPLAY.md` and Appendix A of the paper for deterministic verification commands (`simplex_check.py`, `projective/plain.py`, `triangle_rational.py`, plus optional NumPy/Arb cross-checks).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000034&version=1 ). The one checked statement (for binary projective and regular trine measurements and 0.55 ≤ R ≤ 0.70, the largest visibility U(R) that one common mixture of the two branches in Section 6 can reach, and at U(R) the transfer of every given binary projective local model of visibility R to these measurements) is proved unconditionally using only Lean's three standard axioms. Theorems 1.1–1.4, Corollary 5.1, and Lemmas 3.1 and 3.2 are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in `lean/CLAIM_MAP.tsv` at tag `v2.01`.

## Rights & Third-Party License

- `paper/` and `tex/`: Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
- `verification/projective/data/cert_q5_f12_6918.json.gz` and `verification/projective/data/LICENSE` (also inside `supplement/werner_check_blind.tar.gz`): Derived from Lluís Eriksson's publicly available polytope certificate data, distributed under the original MIT License preserved verbatim at `verification/projective/data/LICENSE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (32 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:07:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:11:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
