/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Sharp elevation of binary qubit models to regular trines

For the two-branch inclusion of Section 6, binary and regular trine
settings already determine the sharp common visibility U(R). This
specialization of Theorem 1.4 also transfers the joint probabilities
of any given binary model. Unrestricted coplanar and four-outcome
measurements and numerical certification of a starting model are separate.
-/

@[expose] public section
noncomputable section
namespace QubitLift
open MeasureTheory
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)

def direction (x : V) := ‖x‖⁻¹ • x

/-- A radial law. Its direction supplies the common uniform sphere variable. -/
def radial : Measure V :=
  volume.withDensity fun x => ENNReal.ofReal (‖x‖ * Real.exp (-‖x‖ ^ 2) / (2 * Real.pi))

def U (R : ℝ) : ℝ :=
  R * (1/2 + (1 + 2 * Real.sqrt 3)/4) / (R + (1 + 2 * Real.sqrt 3)/4)

variable {n : ℕ}

/-- Each effect has mass 1/n and Bloch vector u i / n. -/
def frame (u : Fin n → V) : Prop :=
  (n = 2 ∨ n = 3) ∧ (∀ i, ‖u i‖ = 1) ∧ ∑ i, u i = 0

def response {Ω : Type} [MeasurableSpace Ω] (f : Fin n → Ω → ℝ) : Prop :=
  (∀ i, Measurable (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧ ∀ x, ∑ i, f i x = 1

/-- Relabel both signs of an axis measurement. The labels may coincide. -/
def relabel (R : ℝ) (z : V) (a b : Fin n) (i : Fin n) (c : ℝ) (d : V) : ℝ :=
  (if a = i then (c - R * ⟪z, d⟫) / 2 else 0) +
  (if b = i then (c + R * ⟪z, d⟫) / 2 else 0)

def projective (n : ℕ) (R : ℝ) : Set (Fin n → ℝ → V → ℝ) :=
  convexHull ℝ {P | ∃ z : V, ‖z‖ = 1 ∧ ∃ a b, P = relabel R z a b}

/-- Universal two-branch inclusion, tested on arbitrary scalar and vector
coefficients. Only the mixture must reproduce the desired marginals. -/
def feasible (R v α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ ∀ {n : ℕ} (u : Fin n → V), frame u →
    ∃ (f : Fin n → V → ℝ) (P : Fin n → ℝ → V → ℝ),
      response f ∧ P ∈ projective n R ∧ ∀ i c d,
        (1-α) * (∫ x, f i x * (c - ⟪direction x, d⟫) ∂radial) + α * P i c d =
          (c - v * ⟪u i, d⟫) / n

/-- Lift each Alice setting on the same mixture of the radial law and
the supplied binary-model law. The input F z is the plus response.
The output responses work simultaneously for all Bob outcomes g with
effect coefficients c,d satisfying the displayed binary statistics. -/
def transfers (R v α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : V → Ω → ℝ), (∀ z, ‖z‖ = 1 → Measurable (F z) ∧ ∀ w, F z w ∈ Set.Icc (0 : ℝ) 1) →
    ∀ {n : ℕ} (u : Fin n → V), frame u →
    ∃ (f : Fin n → V → ℝ) (q : Fin n → Ω → ℝ), response f ∧ response q ∧
      ∀ (g : Ω → ℝ) (c : ℝ) (d : V), Measurable g → (∀ w, g w ∈ Set.Icc (0 : ℝ) 1) →
        (∫ w, g w ∂μ) = c →
        (∀ z, ‖z‖ = 1 → (∫ w, F z w * g w ∂μ) = (c - R * ⟪z, d⟫) / 2) →
        ∀ i, (1-α) * (∫ x, f i x * (c - ⟪direction x, d⟫) ∂radial) +
          α * (∫ w, q i w * g w ∂μ) = (c - v * ⟪u i, d⟫) / n

/-- Exact optimum of the common two-branch scheme for every binary
and regular trine orientation, with operational transfer at that optimum.
For every finite qubit POVM on Bob's side the radial responses are
nonnegative and normalized. Sharpness concerns this scheme only. -/
theorem sharp_trine_lift (R : ℝ) (hlo : 55/100 ≤ R) (hhi : R ≤ 70/100) :
    IsProbabilityMeasure radial ∧
    (∀ {m : ℕ} (c : Fin m → ℝ) (d : Fin m → V),
      (∀ j, ‖d j‖ ≤ c j) → ∑ j, c j = 1 → ∑ j, d j = 0 →
      response (fun j x => c j - ⟪direction x, d j⟫)) ∧
    (∃ α, feasible R (U R) α ∧ transfers R (U R) α) ∧
    (∀ v α, feasible R v α → v ≤ U R) := by
  sorry

end QubitLift
