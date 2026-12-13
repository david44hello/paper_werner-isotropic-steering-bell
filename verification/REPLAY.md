# Replay the Werner visibility checks
## version 0.20 · Include independent rational integration for the two-qutrit projective construction.

**Scope.** The projective input is at least 0.6888. The two interval checks at 0.5887 and 0.5451 verify sufficient bounds for the two successive lifts. The stronger analytical result on the reduced triangle domain uses the projective input alone. The numerical three-dimensional exploration contributes no premise to this certificate. A separate check integrates the moments needed for the 0.689 bound for projective measurements on both qutrits.

## Minimal replay

Use a CPU worker, Python 3.11 or later, standard library only, starting in the extracted directory. Verification is offline.

    sha256sum --check SHA256SUMS
    python3 -I -B projective/plain.py --test
    python3 -I -B triangle_rational.py --test
    python3 -I -B simplex_check.py --test

The first program treats [rational coordinates and relabelings](projective/geometry.json) as untrusted proposals. It reconstructs the permutation group, checks all 2,880 strictly supporting triangles exactly and tests their distance from the origin. It then builds the weighted sign matrix by integer bit counts and checks the Frobenius residual over every entry. No floating-point result or external bound is used. The second covers the two-angle problem twice using integer bounds on π and sine, integer square roots and rational allocations. Expected terminal output includes PASS projective .6888 and PASS nested rational check. At the stated settings the inner pass verifies 9,242 rectangles and excludes 310 empty ones. The outer pass verifies 24,472 and excludes 535.

The [third program](simplex_check.py) verifies the projective qutrit arithmetic independently of the formulas for corner and edge integrals. At ε=5/48 enumerate the seven nonempty active sets of the nearest-point projection onto the probability simplex. For each set the conditions are linear inequalities. Clip the original unit triangle by those half-planes and triangulate each polygon. The three edge midpoints with equal weights integrate every polynomial of degree at most two on that triangle exactly, after dividing by its area. This suffices for the mean, second moment and cross moment of the affine errors within each active region. The verified mean is zero, variance 4625/12943872 and linear shrink 24075/2382032. After the signed correction estimate the lower comparison is 34204870000/49642589019 > 0.68902. The program also checks ε=0 and ε=1/8 as controls. No numerical integration is needed for the proof.

## Independent implementations

To also regenerate the rational site list, check the same matrix by an independent integer matrix product and repeat the angle proof on triangular subdivisions with 192-bit Arb, use NumPy and python-flint. The tested worker had NumPy 2.3.5 and python-flint 0.9.0.

    python3 -B projective/export_geometry.py --test
    python3 -B projective/check_input.py --test
    python3 -B triangle_arb.py --test --bits 192

Both projective runs must give the same rational squared residual, at most 1/1,562,500. The Arb run checks a separate 0.5325 baseline, followed by 19,489 inner and 56,587 outer leaves. Both nested runs finish by depth 12.

For the geometric check, the hull has at most 1,442 vertices and thus at most 2,880 facets. Distinct strict supporting triangles attain that count and show squared inradius at least 0.996557. For the sign check, M denotes the average of the supplied sign pairs with simultaneous signed relabelings and transpose symmetrization. G is the Gram matrix of the rational representatives. Since ‖0.6918 G−M‖_F ≤ 0.0008 and the unit Frobenius ball lies in the convex hull of sign products by the random-sign second moment, 0.6918 G/1.0008 is a local sign matrix. Applying the inradius once per side gives the 0.6888 input. The full mathematical arguments for reduction to ordered triangles and nesting accompany the paper.

## Optional numerical exploration

The separate [spherical search](discovery/sphere_gpu.py) and [sample output](discovery/sample_output.txt) illustrate the four-direction conjecture. They are outside the proof. The example used PyTorch 2.14.1 with CUDA and mpmath on an NVIDIA L4. Running the script on a CUDA device without arguments repeats the search. With --test it runs symmetric and numerical integration controls only. Iterates may differ across hardware or library versions. Closure failures in the last search were rechecked at 50 decimal digits. Neither point checks nor local optimization establish a universal inequality.

## Data credit

The [compressed witness](projective/data/cert_q5_f12_6918.json.gz) and [license](projective/data/LICENSE) are from [Lluís Eriksson’s MIT-licensed repository](https://github.com/lluiseriksson/grothendieck-kg3-record/tree/e350709f96dbed29bf42b57b8f0bf7358dd87990). We use its proposed sign pairs, orbit descriptions and face seeds. The rationalized coordinates, exhaustive facet tests and simpler Frobenius certificate here establish a weaker projective number than the source claims. The original source's spectral calculation is unnecessary for this replay. Preserve the license with any redistribution.
