# Werner and Isotropic States Separate Quantum Steering from General-Measurement Bell Nonlocality in Every Dimension

Author: Dave Goel

## Paper (v1.02)

- **Standalone focused paper (`v1.02`, 28 pages, 5 figures, 5 tables, dated December 13, 2026):**
  - Proves strict separation between quantum steering and general-measurement (all-POVM) Bell nonlocality for both bipartite Werner states $W_d(\eta)$ and isotropic states $I_d(\eta)$ in every local dimension $d \ge 2$ (and more generally proves topological interiority in $\mathcal{L}_{\mathrm{POVM}}$ for full-rank states on the all-POVM steering boundary admitting uniform $o(\sqrt{r})$ hyperplane-overlap bounds).
  - Surpasses Werner's 1989 threshold $1 - 1/d$ for every $d \ge 3$ by a uniform constant fraction of the remaining interval $[1 - 1/d, 1]$ for projective-versus-general ($\ge 1/882$) and projective-versus-projective measurements (with explicit relative margins for isotropic states and explicit all-POVM margins in every $d \ge 3$).
  - Constructs a purely analytic two-qutrit projective local model past $\eta = 0.68902268$ (surpassing $2/3$ by $6.71\%$ of $[2/3, 1]$).
  - Elevates two-qubit general-measurement Bell locality past $v = 1/2$ to $v > 0.56095466$ via two-stage nested POVM elevation built on a self-contained exact-integer whole-sphere projective certificate $R_0 = 0.6888$ derived from Lluís Eriksson's MIT-licensed 2026 polytope data.
  - **Zenodo DOI:** `https://doi.org/10.5281/zenodo.25158338` (paper PDF + exact-integer verification archive `werner_check_blind.tar.gz`; Hexagon preprint link added upon publication).

## Exact-Integer Verification Archive (`werner_check_blind.tar.gz`)

The verification archive backing Appendix A is included both as a single tarball (`supplement/werner_check_blind.tar.gz`) and unpacked under `verification/` for easy browsing:

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `werner_check_blind.tar.gz` | `2,302,525` | `c147b799c39f87bf1ac90b8bd7a19debcdefa390d686699958c27171ecadad30` |

See `verification/REPLAY.md` and Appendix A of the paper for deterministic verification commands (`simplex_check.py`, `projective/plain.py`, `triangle_rational.py`, plus optional NumPy/Arb cross-checks).

## What is in this repository

- `paper/` — frozen PDF of the paper (`goel_werner_steering_bell_v1.02.pdf`, MD5 `b205eafebe5b1f3ba63062e6efb1c832`).
- `tex/` — single-file public LaTeX source (`goel_werner_steering_bell_v1.02.tex`, MD5 `f69fc0fcaa552a8ea0bf7e7b2c2a6877`, with all five vector figures inlined).
- `supplement/` — exact frozen verification archive `werner_check_blind.tar.gz`.
- `verification/` — unpacked verification scripts, `SHA256SUMS`, `REPLAY.md`, and `projective/data/` including Lluís Eriksson's MIT `LICENSE` preserved verbatim.

## Rights & Third-Party License

- `paper/` and `tex/`: All rights reserved. (Version 1 contains no Lean formalization yet; Lean 4 formalization enters with version 2.)
- `verification/projective/data/cert_q5_f12_6918.json.gz` and `verification/projective/data/LICENSE` (also inside `supplement/werner_check_blind.tar.gz`): Derived from Lluís Eriksson's publicly available polytope certificate data, distributed under the original MIT License preserved verbatim at `verification/projective/data/LICENSE`.
