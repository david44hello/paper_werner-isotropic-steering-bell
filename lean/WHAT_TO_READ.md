# Sharp two-branch elevation of binary qubit models to regular trines

[Theorem 1.4](https://doi.org/10.5281/zenodo.25158337) studies how to extend a local model beyond binary measurements. The [comparison](RegistryChallenge.lean) proves an exact optimization result within the scheme of Sections 6.1–6.4 and gives the response transfer for a supplied model. The [solution](RegistrySolution.lean) uses Mathlib directly.

## Problem

A qubit measurement with finitely many outcomes has an effect for each outcome. In Bloch coordinates an effect is a scalar mass c and a real three-vector d. Positivity requires ‖d‖ ≤ c. For a measurement the masses add to one and the vectors add to zero.

Alice's setting in the theorem is a family of n unit vectors uᵢ summing to zero. Each effect has mass 1/n and vector uᵢ/n. The two allowed sizes have a simple geometry.

| n | Setting | Distance D between distinct directions |
|---|---|---|
| 2 | Antipodal pair | 2 |
| 3 | Regular trine, with pairwise angles 120° | √3 |

All orientations are allowed. For outcome i and Bob's effect (c,d) the joint probability in the two-qubit Werner model of visibility v is

```text
(c − v uᵢ·d) / n.
```

The proof uses this formula directly. It does not require a matrix representation of the state.

## What is optimized

Choose **one weight α** between zero and one, before either party chooses a setting. The [definition of feasibility](RegistryChallenge.lean) allows two resources.

1. With weight 1−α the parties share a point x in real three-space with Lebesgue density ‖x‖ exp(−‖x‖²)/(2π). Alice can use any measurable probability response depending on x and the local setting. Bob uses c−X·d with X = x/‖x‖ for x ≠ 0 and X = 0 at zero.
2. With weight α, Alice uses a convex combination of binary projective measurements at visibility R. A unit axis z gives the two joint probabilities (c−R z·d)/2 and (c+R z·d)/2. Alice may relabel both signs arbitrarily, even to the same outcome.

Only the mixture needs the target marginal. Its identity must hold as a linear function of all coefficients c,d. This represents the mass-and-moment inclusion of Section 6.1. The proof uses a radial sample whose direction is uniform on the sphere. Averaging an Alice response over the independent radius gives the usual directional description. Lean works with the displayed density directly.

## Constructing both branches

**Radial branch.** Alice reports the label with the largest score X·uᵢ, splitting ties equally. Reflection symmetry gives each label mean mass 1/n. The proof derives the directional moments by integration. In polar coordinates the mass integral reduces to twice the integral of r³ exp(−r²) over the positive half-line. In Cartesian coordinates the absolute first moment in a unit direction reduces to a product of three one-dimensional integrals. For any unit axis z this gives E|X·z| = 1/2. Reflecting about the axis then gives

```text
E[sign(X·z) (X·d)] = z·d / 2.
```

The key identity is pointwise. Write fᵢ(X) for the share of outcome i. For both allowed sizes, even on ties,

```text
fᵢ(X) − fᵢ(−X) = (sum over j of sign(X·(uᵢ−uⱼ))) / (n−1).
```

Central symmetry and the signed moment give E[fᵢ(X) X·d] = n(uᵢ·d)/(4(n−1)D). For any other response, the weighted mean score at each sample is at most the largest score. This gives the radial upper bound even for responses depending on the radius.

**Projective branch.** Mix uniformly over ordered pairs of different labels i,j. Measure along (uᵢ−uⱼ)/D and assign the plus sign to i and the minus sign to j. Summing the contributions gives the target formula at visibility RD/2. No other convex mixture can improve the same linear test, since every chord has length at most D.

## Sharpness with one weight

The two branches give the following exact tests.

| Setting | Radial branch | Projective branch |
|---|---|---|
| Binary | 1/2 | R |
| Regular trine | 3√3/8 | R√3/2 |

For each row the weighted sum bounds v from above. This follows by testing each outcome against c = 0 and d = −uᵢ and summing. These are linear tests of the inclusion. The proof constructs both frames explicitly and covers α = 0 and α = 1.

For 0.55 ≤ R ≤ 0.70 the binary bound increases with α and the trine bound decreases. They coincide at α = b/(R+b), with b = (1+2√3)/4. The constructed responses realize both rows at this same weight, for every setting. Thus the maximum common visibility is **U(R) = R(1/2+b)/(R+b)**.

## Transfer to a local model

The optimum above needs no initial local model. To transfer probabilities, supply a probability space and a measurable plus response F_z taking values in [0,1] for each unit axis z. The proof builds Alice's responses for each setting before considering Bob's outcomes. On the binary branch, convexity preserves measurability and normalization through each relabelling and mixture.

For every compatible measurable Bob response g in [0,1] with E[g] = c and E[F_z g] = (c−R z·d)/2 for every unit z, the two weighted joint integrals give the target value at U(R). The same construction works for all compatible outcomes. The radial responses on Bob's side are separately proved measurable, nonnegative and normalized for every finite qubit measurement. No joint measurability in the setting parameter is asserted.

## Scope of the comparison

The result concerns one lift on the binary and regular trine settings. Asymmetric three-outcome settings, unrestricted coplanar or general Alice measurements, iterated lifts, the numerical starting certificate, higher-dimensional constructions, and general steering separation are outside the comparison. Optimality is specific to this two-branch inclusion.

The [claim map](CLAIM_MAP.tsv) refers to the [version 1.02 source](https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v1.02). Twelve [supporting results](WernerSteeringBell.lean) are separate. Their hypotheses and scope matter.

| Results | Content and limits |
|---|---|
| t01–t06 | Simplex integrals, threshold formulas, interiority, whitening, clipping, moment inequalities and visibility calculations. The full quantum models, conditional Haar construction and Gaussian realization of signs remain in the paper. |
| t07–t08 | Qutrit projection, integrals and cancellation algebra. These results do not construct the qutrit local model. |
| t09–t11 | Elevation algebra, deletion geometry and edge allocations. The full convex separation and spherical integration for general measurements remain separate. |
| t12 | A Frobenius support inequality and numerical bounds. The finite projective witness is in the [paper's verification supplement](https://github.com/david44hello/paper_werner-isotropic-steering-bell/blob/v1.02/verification/projective/plain.py). |

## Checking the proof

See [How to verify](README.md) and the [13 axiom probes](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks a declaration export. Its inventory reads the public, server and private parts of split modules.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified` and bundled NanoDa. For a seventh run, pass the generated `export.ndjson.nanoda.json` to standalone NanoDa 0.4.32. These last two runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The probes above list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
