-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Analytical Components of Werner and Isotropic Steering--Bell Separation

Shared mathematical definitions supporting the formalized analytical components of all four
main theorems in the paper *Werner and Isotropic States Separate Quantum Steering from
General-Measurement Bell Nonlocality in Every Dimension*:
* Projective steering threshold formulas, simplex extremum integrals, and Gaussian-update
  moment formulas (`§2.2`--`§2.3`);
* Convex-ball interiority, Haar small-overlap cap bound, POVM-dual whitening contraction and
  trace support inequality, signed clipping algebra, repair mixture cancellation, Krivine
  series/hyperbolic-sine bounds, and asymptotic/quantitative extrapolation gain (`§3`);
* Conditional Haar moment algebra/tail-integral inequalities and explicit high-dimensional
  visibility margins (`§4`, `§5.4`);
* Two-qutrit Euclidean simplex projection KKT geometry, exact iterated moment integration,
  residual cancellation algebra, and numerical visibility lower bound (`§5`);
* Two-qubit elevation maps `M_b`, `F`, `U`, dual edge-allocation algebra, four-vertex deletion,
  planar and nearest-face south-cap scalar certificates, sign-matrix Frobenius support
  inequality, and certified numerical hierarchy (`§6`, `App. A.1`).

## Scope note
This supporting library formalizes the explicit analytical, algebraic, integral, matrix-trace, and
numerical components listed above. Full quantum local models, steering-threshold
interpretations, Haar and conditional-moment measure derivations, Gaussian sign realizations,
geometric-to-locality / convex-separation reductions, weak-`*` compactness and Borel
extensions (`§2`--`§3`, `§6.1`--`§6.2`), spherical Voronoi integration (`§6.5`), and the
exact-integer verification of Eriksson's `1,442`-vertex polytope and `5,486`-term sign-matrix
residual (`verification/projective/plain.py` in the published paper repository) are outside
these supporting modules. The separate comparison in RegistrySolution proves
the sharp two-branch lift for binary settings and regular trines.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators

/-! ### Section 2: Steering thresholds and Gaussian-update visibility -/

/-- Exact projective steering threshold `s_p^W(d) = 1 - 1/d` for `d`-dimensional Werner states. -/
noncomputable def wernerProjThreshold (d : ℕ) : ℝ :=
  1 - 1 / (d : ℝ)

/-- Harmonic number `H_d = ∑_{k=1}^d 1/k`. -/
noncomputable def harmonicNum (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + 1)

/-- Exact projective steering threshold `s_p^iso(d) = (H_d - 1)/(d - 1)` for `d`-dimensional
isotropic states. -/
noncomputable def isoProjThreshold (d : ℕ) : ℝ :=
  (harmonicNum d - 1) / ((d : ℝ) - 1)

/-- Gaussian-update visibility shrinkage factor `c_G(β) = β / (exp β - 1)`. -/
noncomputable def gaussianFactor (β : ℝ) : ℝ :=
  β / (Real.exp β - 1)

/-! ### Section 3: Whitening, signed clipping, and Krivine repair -/

/-- Whitening parameter `α = m^2 δ`. -/
noncomputable def whitenAlpha (m : ℕ) (δ : ℝ) : ℝ :=
  ((m : ℝ) ^ 2) * δ

/-- Whitening depolarizing weight `κ = α^2 / (16 λ_A)`. -/
noncomputable def whitenKappa (lamA α : ℝ) : ℝ :=
  α ^ 2 / (16 * lamA)

/-- Asymptotic small-overlap choice `δ(ε) = √(Ω(ε) √ε)`. -/
noncomputable def asymptoticDelta (Ω : ℝ → ℝ) (ε : ℝ) : ℝ :=
  Real.sqrt (Ω ε * Real.sqrt ε)

/-- Alice `L^2` bound `U_A = √(2 / (λ_A δ))`. -/
noncomputable def aliceBoundUA (lamA δ : ℝ) : ℝ :=
  Real.sqrt (2 / (lamA * δ))

/-- Bob `L^2` clipping-error bound `V_B = (1 + 2 / λ_B) ε √(Ω(ε))`. -/
noncomputable def bobBoundVB (lamB : ℝ) (Ω : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (1 + 2 / lamB) * ε * Real.sqrt (Ω ε)

/-- Net extrapolation factor `L = (1 - κ)(1 + ε) / (1 + 8 U_A V_B + V_B)`. -/
noncomputable def netExtrapolationGain (κ ε UA VB : ℝ) : ℝ :=
  (1 - κ) * (1 + ε) / (1 + 8 * UA * VB + VB)

/-- Positive part `max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Signed extrapolation `q_j = (1 + ε) g_j - ε b_j`. -/
def signedExtrapolation (ε g b : ℝ) : ℝ :=
  (1 + ε) * g - ε * b

/-- Total negative mass `Z = ∑_j (-q_j)_+`. -/
def totalNegMass {ι : Type*} [Fintype ι] (ε : ℝ) (g b : ι → ℝ) : ℝ :=
  ∑ j, posPart (-(signedExtrapolation ε (g j) (b j)))

/-- Clipped Bob probability `c̃_j = (q_j)_+ / (1 + Z)`. -/
noncomputable def clippedProb {ι : Type*} [Fintype ι] (ε : ℝ) (g b : ι → ℝ) (j : ι) : ℝ :=
  posPart (signedExtrapolation ε (g j) (b j)) / (1 + totalNegMass ε g b)

/-- Normalized clipping error `e_j = (c̃_j - q_j) / b_j`. -/
noncomputable def normClipError {ι : Type*} [Fintype ι] (ε : ℝ) (g b : ι → ℝ) (j : ι) : ℝ :=
  (clippedProb ε g b j - signedExtrapolation ε (g j) (b j)) / b j

/-! ### Section 4: Conditional Haar moment bound and uniform high-dimensional margins -/

/-- Conditional Haar fourth-moment expression
`q^2 y^2 + 4 q(1 - q) y(d - y)/(d - 1) + (1 - q)^2 · 2(d - y)^2/(d(d - 1))`. -/
noncomputable def condHaarSecondMoment (d : ℕ) (q y : ℝ) : ℝ :=
  q ^ 2 * y ^ 2 +
  4 * q * (1 - q) * (y * ((d : ℝ) - y) / ((d : ℝ) - 1)) +
  (1 - q) ^ 2 * (2 * ((d : ℝ) - y) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)))

/-- Conditional Haar clipping-error `L^2` bound `V_B(d, ε) = √(1 - 1/d) (1 + ε) ε^{3/2}`. -/
noncomputable def condHaarVB (d : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / (d : ℝ)) * (1 + ε) * (ε * Real.sqrt ε)

/-! ### Section 5: Purely analytic two-qutrit simplex projection -/

/-- Exact KKT threshold `τ(q) = max_{∅ ≠ J ⊆ Fin 3} ((∑_{j ∈ J} q_j) - 1) / |J|` for
Euclidean projection of `q` (with `∑ q_j = 1`) onto the probability simplex `Δ_2`. -/
noncomputable def qutritShift (q : Fin 3 → ℝ) : ℝ :=
  max (max (max (q 0 - 1) (q 1 - 1)) (q 2 - 1))
      (max (max ((q 0 + q 1 - 1) / 2) ((q 0 + q 2 - 1) / 2))
           (max ((q 1 + q 2 - 1) / 2) 0))

/-- Euclidean simplex projection `C_j(q) = (q_j - τ(q))_+`. -/
noncomputable def qutritProj (q : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  posPart (q j - qutritShift q)

/-- Simplex projection residual `δ_j(q) = C_j(q) - q_j`. -/
noncomputable def qutritDelta (q : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  qutritProj q j - q j

/-- Squared Euclidean projection distance `D_0(q) = ∑_j δ_j(q)^2`. -/
noncomputable def qutritD0 (q : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, (qutritDelta q j) ^ 2

/-- Closed-form qutrit simplex variance `V_B^2(ε) = ε^3 (1/3 + ε/2) / (1 + ε)^2`. -/
noncomputable def qutritVbSq (ε : ℝ) : ℝ :=
  ε ^ 3 * (1 / 3 + ε / 2) / (1 + ε) ^ 2

/-- Closed-form qutrit harmonic projection coefficient `r(ε) = ε^2 (1 + 7ε/3 + ε^2) / (1 + ε)^3`. -/
noncomputable def qutritR (ε : ℝ) : ℝ :=
  ε ^ 2 * (1 + 7 * ε / 3 + ε ^ 2) / (1 + ε) ^ 3

/-- Chosen qutrit extrapolation parameter `ε = 5/48`. -/
noncomputable def qutritEps : ℝ := 5 / 48

/-- Target two-qutrit Werner basis correlation `9 P_η(i, j) = 1 - (η / 2)(3 w_{ij} - 1)`. -/
noncomputable def qutritWernerTarget (η w : ℝ) : ℝ :=
  (1 - (η / 2) * (3 * w - 1)) / 9

/-! ### Section 6 & Appendix A.1: Two-qubit nested POVM elevation -/

/-- One-sided elevation map `M_b(R) = R (1/2 + b) / (R + b)`. -/
noncomputable def elevMap (b R : ℝ) : ℝ :=
  R * (1 / 2 + b) / (R + b)

/-- Reduced-triangle parameter `b_red = √6 / 4`. -/
noncomputable def bRed : ℝ := Real.sqrt 6 / 4

/-- Great-circle / ternary parameter `b_tr = (1 + 2 √3) / 4`. -/
noncomputable def bTr : ℝ := (1 + 2 * Real.sqrt 3) / 4

/-- Tetrahedral-cap parameter `b = 17/20`. -/
noncomputable def bTet : ℝ := 17 / 20

/-- Reduced-triangle elevation map `F(R) = M_{√6/4}(R)`. -/
noncomputable def elevF (R : ℝ) : ℝ := elevMap bRed R

/-- Great-circle / ternary elevation map `U(R) = M_{(1 + 2√3)/4}(R)`. -/
noncomputable def elevU (R : ℝ) : ℝ := elevMap bTr R

/-- Certified whole-sphere projective input visibility `R_0 = 0.6888`. -/
noncomputable def R0_val : ℝ := 6888 / 10000

/-- First tetrahedral-cap lift `R_1 = M_{17/20}(R_0) = 23247 / 38470`. -/
noncomputable def R1_val : ℝ := 23247 / 38470

/-- Second tetrahedral-cap lift `R_2 = M_{17/20}(R_1) = 627669 / 1118930`. -/
noncomputable def R2_val : ℝ := 627669 / 1118930

/-- Great-circle edge half-length `g_circle(x) = sin(π x)`. -/
noncomputable def gCircle (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

/-- Reduced-triangle edge half-length lower bound
`g_red(x) = √(2(1 - cos(π x)) / (2 - cos(π x)))`. -/
noncomputable def gRed (x : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.cos (Real.pi * x)) / (2 - Real.cos (Real.pi * x)))

/-- Euclidean inner product on `ℝ^3` (represented as `Fin 3 → ℝ`). -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm on `ℝ^3`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

/-- Euclidean norm on `ℝ^3`. -/
noncomputable def norm3 (u : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 u)

/-- South-cap parameter `q(h)` across the three height bands of Table 2 (`§6.5`). -/
noncomputable def tetCapQ (h : ℝ) : ℝ :=
  if h ≤ 225 / 1000 then 0
  else if h ≤ 260 / 1000 then 3 / 100
  else 13 / 100

/-- South-cap radial constant `A(h)` across the three height bands of Table 2 (`§6.5`). -/
noncomputable def tetCapA (h : ℝ) : ℝ :=
  if h ≤ 225 / 1000 then 250 / 1000
  else if h ≤ 260 / 1000 then 247 / 1000
  else 230 / 1000

/-- Effective visibility `ṽ(h, v) = (1 - q(h))(v - q(h) h)` on the upper sphere (`§6.5`). -/
noncomputable def tetVtilde (h v : ℝ) : ℝ :=
  (1 - tetCapQ h) * (v - tetCapQ h * h)

/-- Face circumradius `r_circ(h) = √(1 - h^2)` (`§6.5`). -/
noncomputable def tetRcirc (h : ℝ) : ℝ :=
  Real.sqrt (1 - h ^ 2)

end WernerSteeringBell
