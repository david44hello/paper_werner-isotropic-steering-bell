# Sharp two-branch elevation of binary qubit models to regular trines

A binary projective measurement has two opposite directions. A **regular trine** has three directions 120° apart in any plane through the origin. How much visibility can one retain when extending a binary local model to handle both kinds of setting?

For two-qubit Werner correlations the [compared theorem](lean/RegistryChallenge.lean) gives the exact optimum **within the two-branch scheme of Section 6** of [the paper](https://doi.org/10.5281/zenodo.25158337). For 0.55 ≤ R ≤ 0.70 it is

```text
b = (1 + 2√3)/4
U(R) = R(1/2 + b)/(R + b).
```

One branch shares a radial sample in three real dimensions. The other randomizes over relabelled binary measurements at visibility R. A single mixing weight works in every orientation. The [Lean proof](lean/RegistrySolution.lean) constructs the optimal simulation, proves that no weight improves on it, and transfers any supplied compatible binary model to the new visibility.

[Proof guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md) · [Claim map](lean/CLAIM_MAP.tsv)

This specialization of Theorem 1.4 excludes asymmetric ternary, unrestricted coplanar and general measurements on the lifted side. It does not certify a starting model, give the full steering separation or bound the visibility of unrestricted local models. The twelve supporting results are separate.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
