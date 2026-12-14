# Sharp two-branch elevation of binary qubit models to regular trines

See [the paper](https://doi.org/10.5281/zenodo.25158337), Theorem 1.4 and Sections 6.1–6.4.

The [sole comparison](RegistryChallenge.lean) covers binary projective measurements and regular equal-weight trines in every orientation. For 0.55 ≤ R ≤ 0.70, put b = (1+2√3)/4. Lean proves that U(R) = R(1/2+b)/(R+b) is the largest common visibility in the radial and relabelled-projective mixture. It also proves the transfer of joint probabilities for a supplied binary local model. The sharpness statement needs no starting model.

The [guide](WHAT_TO_READ.md) explains the [proof](RegistrySolution.lean) and [twelve supporting declarations](CLAIM_MAP.tsv). The comparison excludes asymmetric three-outcome, unrestricted coplanar and general Alice measurements, certification of a starting model and higher-dimensional results.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
