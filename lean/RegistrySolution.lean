/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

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

end QubitLift
end
end

noncomputable section
namespace QubitLift
open MeasureTheory
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

private def density (x : V) : ℝ := ‖x‖ * Real.exp (-‖x‖ ^ 2) / (2 * Real.pi)

private lemma density_nonneg (x : V) : 0 ≤ density x := by unfold density; positivity

private lemma density_meas : Measurable density := by
  unfold density
  fun_prop

private lemma density_int : ∫ x, density x = 1 := by
  have h : (∫ r : ℝ in Set.Ioi 0, r ^ 3 * Real.exp (-r ^ 2)) = 1/2 := by
    have hi := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 3) (by norm_num) (by norm_num)
    rw [show ((3 : ℝ) + 1)/2 = 1+1 by norm_num, Real.Gamma_add_one (by norm_num : (1:ℝ) ≠ 0),
      Real.Gamma_one] at hi
    norm_num at hi
    exact hi
  unfold density
  rw [integral_div, integral_fun_norm_addHaar volume (fun r => r * Real.exp (-r ^ 2))]
  have hb : volume.real (Metric.ball (0 : V) 1) = Real.pi * 4 / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  simp only [V, finrank_euclideanSpace_fin, hb, smul_eq_mul, nsmul_eq_mul]
  norm_num
  simp_rw [← mul_assoc, ← pow_succ, h]
  field_simp
  ring

private theorem radial_prob : IsProbabilityMeasure radial := by
  have hi : Integrable density := Integrable.of_integral_ne_zero (by rw [density_int]; norm_num)
  constructor
  change (volume.withDensity (fun x => ENNReal.ofReal (density x))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall density_nonneg),
    density_int, ENNReal.ofReal_one]

private lemma radial_eq (f : V → ℝ) :
    (∫ x, f x ∂radial) = ∫ x, density x * f x := by
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (density x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul density_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]

private lemma rotate (L : V ≃ₗᵢ[ℝ] V) (f : V → ℝ) :
    (∫ x, f (L x) ∂radial) = ∫ x, f x ∂radial := by
  rw [radial_eq, radial_eq, ← L.measurePreserving.integral_comp
    L.toHomeomorph.measurableEmbedding (fun x => density x * f x)]
  simp only [density, L.norm_map]

private lemma dir_map (L : V ≃ₗᵢ[ℝ] V) (x) : direction (L x) = L (direction x) := by
  simp [direction]

private lemma coord :
    (∫ x : V, |x.ofLp 0| * Real.exp (-‖x‖ ^ 2)) = Real.pi := by
  let f : Fin 3 → ℝ → ℝ := fun i t =>
    if i = 0 then |t| * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  have h₀ : (∫ t, |t| * Real.exp (-t ^ 2)) = 1 := by
    have hi := integral_comp_abs (f := fun t => t * Real.exp (-t ^ 2))
    have hj := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 1) (by norm_num) (by norm_num)
    norm_num at hi hj
    rw [hi, hj]; norm_num
  have h₁ := integral_gaussian 1
  norm_num at h₁
  have e (x : V) : |x.ofLp 0| * Real.exp (-‖x‖ ^ 2) = ∏ i, f i (x.ofLp i) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), ← Finset.sum_neg_distrib,
      Real.exp_sum]
    simp [Fin.prod_univ_succ, f, Real.norm_eq_abs, mul_assoc]
  simp_rw [e]
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun x => ∏ i, f i (x i)), integral_fintype_prod_volume_eq_prod f]
  simp [Fin.prod_univ_succ, f, h₀, h₁, Real.sq_sqrt Real.pi_pos.le]

private lemma abs_moment (z : V) (hz : ‖z‖ = 1) :
    (∫ x, |⟪direction x, z⟫| ∂radial) = 1/2 := by
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  let L := (Submodule.span ℝ {e-z})ᗮ.reflection
  have hL : L e = z := Submodule.reflection_sub (he.trans hz.symm)
  rw [← rotate L (fun x => |⟪direction x, z⟫|)]
  simp_rw [dir_map, ← hL, L.inner_map_map]
  rw [radial_eq]
  have eq (x : V) : density x * |⟪direction x, e⟫| =
      |x.ofLp 0| * Real.exp (-‖x‖ ^ 2) / (2 * Real.pi) := by
    by_cases h : x = 0
    · simp [h, density]
    rw [real_inner_comm, show e = EuclideanSpace.single 0 1 from rfl,
      EuclideanSpace.inner_single_left]
    simp only [direction, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_one,
      one_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), density]
    have h' := norm_ne_zero_iff.mpr h
    field_simp
  simp_rw [eq]
  rw [integral_div, coord]
  field_simp

attribute [local instance] radial_prob

private lemma dir_bound (x : V) : ‖direction x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h, direction]
  · exact (norm_smul_inv_norm (𝕜 := ℝ) h).le

private lemma proj_meas (d : V) : Measurable (fun x => ⟪direction x, d⟫) := by
  have h : Measurable direction := by unfold direction; fun_prop
  exact (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := d))).measurable.comp h

private lemma proj_bound (x d : V) : |⟪direction x, d⟫| ≤ ‖d‖ := by
  simpa using (abs_real_inner_le_norm (direction x) d).trans
    (mul_le_mul_of_nonneg_right (dir_bound x) (norm_nonneg d))

private lemma born {m : ℕ} (c : Fin m → ℝ) (d : Fin m → V)
    (hc : ∀ j, ‖d j‖ ≤ c j) (ht : ∑ j, c j = 1) (hd : ∑ j, d j = 0) :
    response (fun j x => c j - ⟪direction x, d j⟫) := by
  refine ⟨fun _ => measurable_const.sub (proj_meas _), fun j x =>
    sub_nonneg.mpr ((le_abs_self _).trans ((proj_bound x _).trans (hc j))), fun x => ?_⟩
  rw [Finset.sum_sub_distrib, ht, ← inner_sum, hd, inner_zero_right, sub_zero]

private lemma int_proj_mul (d : V) {f : V → ℝ} (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable (fun x => f x * ⟪direction x, d⟫) radial := by
  refine (integrable_const ‖d‖).mono' (hm.mul (proj_meas d)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans (proj_bound x d)

private def sign (r : ℝ) : ℝ := if r > 0 then 1 else if r < 0 then -1 else 0

private lemma sign_meas (z : V) : Measurable fun x => sign ⟪direction x, z⟫ := by
  unfold sign
  exact Measurable.ite (measurableSet_lt measurable_const (proj_meas z)) measurable_const
    (Measurable.ite (measurableSet_lt (proj_meas z) measurable_const) measurable_const measurable_const)

private lemma sign_bound (r : ℝ) : |sign r| ≤ 1 := by unfold sign; split_ifs <;> norm_num

private lemma sign_mul (r : ℝ) : sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [sign, h, h.not_gt, abs_of_neg h]
  · simp [sign, h]
  · simp [sign, h, abs_of_pos h]

private lemma sign_moment (z d : V) (hz : ‖z‖ = 1) :
    (∫ x, sign ⟪direction x, z⟫ * ⟪direction x, d⟫ ∂radial) = ⟪z,d⟫ / 2 := by
  let L := (Submodule.span ℝ {z}).reflection
  have hL : L z = z := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self _)
  have left (x) : ⟪direction (L x), z⟫ = ⟪direction x, z⟫ := by
    rw [dir_map]
    exact (congrArg (inner ℝ (L (direction x))) hL.symm).trans (L.inner_map_map _ _)
  have right (x) : ⟪direction (L x), d⟫ = 2 * ⟪z,d⟫ * ⟪direction x, z⟫ - ⟪direction x, d⟫ := by
    rw [dir_map]
    unfold L
    rw [Submodule.reflection_singleton_apply]
    simp [two_smul, inner_sub_left, inner_add_left, real_inner_smul_left, hz,
      real_inner_comm z (direction x)]
    ring
  let g := fun x => sign ⟪direction x, z⟫ * ⟪direction x, d⟫
  have ig : Integrable g radial := int_proj_mul d (sign_meas _) fun _ => sign_bound _
  have he (x) : g (L x) = 2 * ⟪z,d⟫ * |⟪direction x,z⟫| - g x := by
    unfold g
    rw [left, right, ← sign_mul]
    ring
  have h := rotate L g
  simp_rw [he] at h
  have ia := Integrable.of_integral_ne_zero ((abs_moment z hz).trans_ne (by norm_num))
  rw [integral_sub (ia.const_mul _) ig, integral_const_mul, abs_moment z hz] at h
  change (∫ x, g x ∂radial) = _
  linarith

private def win (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  if ∀ j, t j ≤ t i then 1 else 0

private def share (t : Fin n → ℝ) (i : Fin n) := win t i / ∑ j, win t j

private lemma win_nn (t : Fin n → ℝ) (i : Fin n) : 0 ≤ win t i := by
  unfold win; split <;> norm_num

private lemma share_sum (t : Fin n → ℝ) (hn : 0 < n) : ∑ i, share t i = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i, hi, h⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  have h1 : win t i = 1 := ite_eq_left_iff.mpr fun h' =>
    (h' fun j => h j (Finset.mem_univ _)).elim
  have hp : 0 < ∑ j, win t j := lt_of_lt_of_le (by rw [h1]; norm_num : 0 < win t i)
    (Finset.single_le_sum (fun k _ => win_nn t k) hi)
  unfold share
  rw [← Finset.sum_div, div_self hp.ne']

private lemma share_max (t : Fin n → ℝ) (i : Fin n) (hm : ∀ j, t j ≤ t i) (hn : 0 < n) :
    ∑ j, share t j * t j = t i := by
  calc
    _ = ∑ j, share t j * t i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ∀ k, t k ≤ t j
      · rw [(hm j).antisymm (h i)]
      · simp [share, win, h]
    _ = t i := by rw [← Finset.sum_mul, share_sum _ hn, one_mul]

private lemma share_perm (t : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    share (t ∘ e) i = share t (e i) := by
  have h (j) : win (t ∘ e) j = win t (e j) := by
    have he : (∀ k, t (e k) ≤ t (e j)) ↔ (∀ k, t k ≤ t (e j)) :=
      (e.surjective.forall (p := fun k => t k ≤ t (e j))).symm
    simp only [win, Function.comp_apply, he]
  unfold share
  simp_rw [h]
  rw [Equiv.sum_comp e (win t)]

private lemma sign_eq (a b : ℝ) : sign (a - b) =
    (if b < a then (1 : ℝ) else if a < b then -1 else 0) := by
  simp [sign, sub_pos, sub_neg]

private lemma two_odd (t : Fin 2 → ℝ) (i : Fin 2) :
    share t i - share (-t) i = ∑ j, sign (t i - t j) := by
  fin_cases i <;> simp only [share, Fin.sum_univ_two, win, Fin.forall_fin_two,
    Pi.neg_apply, neg_le_neg_iff, sign_eq] <;>
    rcases lt_trichotomy (t 0) (t 1) with h|h|h
  all_goals first | norm_num [h, h.le, h.not_gt, h.not_ge] | norm_num [h]

private lemma three_odd (t : Fin 3 → ℝ) (i : Fin 3) :
    share t i - share (-t) i = (∑ j, sign (t i - t j)) / 2 := by
  suffices h : ∀ s : Fin 3 → ℝ,
      share s 0 - share (-s) 0 = (∑ j, sign (s 0 - s j)) / 2 by
    let e := Equiv.swap (0 : Fin 3) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    have hh := h (t ∘ e)
    rw [share_perm, show -(t ∘ e) = (-t) ∘ e from rfl, share_perm, he] at hh
    simpa only [Function.comp_apply, he, Equiv.sum_comp e (fun j => sign (t i - t j))] using hh
  intro s
  have f3 (p : Fin 3 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
    simp [Fin.forall_fin_succ]
  simp only [share, Fin.sum_univ_three, win, f3, Pi.neg_apply,
    neg_le_neg_iff, le_refl, true_and, sign_eq, lt_self_iff_false, ite_false]
  have cmp (a b : ℝ) : (a < b ∧ ¬ b < a) ∨ (a = b) ∨ (b < a ∧ ¬ a < b) := by
    rcases lt_trichotomy a b with h|h|h
    · exact Or.inl ⟨h, h.not_gt⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, h.not_gt⟩)
  rcases cmp (s 0) (s 1) with ⟨h,h'⟩|h|⟨h,h'⟩ <;>
    rcases cmp (s 0) (s 2) with ⟨k,k'⟩|k|⟨k,k'⟩ <;>
    rcases cmp (s 1) (s 2) with ⟨l,l'⟩|l|⟨l,l'⟩ <;> try linarith
  all_goals norm_num [← not_lt, *]

private def gap (n : ℕ) : ℝ := if n = 2 then 2 else Real.sqrt 3
private lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; split <;> positivity

private lemma card_pos {u : Fin n → V} (hu : frame u) : 0 < n := by
  rcases hu.1 with rfl|rfl <;> decide

private lemma frame_dot {u : Fin n → V} (hu : frame u) {i j : Fin n} (h : i ≠ j) :
    ⟪u i, u j⟫ = if n = 2 then -1 else -1/2 := by
  have h₀ := hu.2.2
  have self (k) : ⟪u k, u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu.2.1]; norm_num
  have s (k) : ∑ l, ⟪u k, u l⟫ = 0 := by rw [← inner_sum, h₀, inner_zero_right]
  rcases hu.1 with rfl|rfl
  · have a := s 0
    rw [Fin.sum_univ_two, self] at a
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      norm_num [real_inner_comm (u 0) (u 1)]; linarith
  · have a := s 0
    have b := s 1
    have c := s 2
    simp only [Fin.sum_univ_three, self, real_inner_comm (u 1) (u 0),
      real_inner_comm (u 2) (u 0), real_inner_comm (u 2) (u 1)] at a b c
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      norm_num [real_inner_comm (u 1) (u 0), real_inner_comm (u 2) (u 0),
        real_inner_comm (u 2) (u 1)]; linarith

private lemma frame_gap {u : Fin n → V} (hu : frame u) {i j : Fin n} (h : i ≠ j) :
    ‖u i - u j‖ = gap n := by
  have hp := gap_pos n
  have e := norm_sub_sq_real (u i) (u j)
  rw [frame_dot hu h, hu.2.1, hu.2.1] at e
  unfold gap at *
  split at e <;> rename_i he <;> simp only [he, ite_true, ite_false] <;>
    nlinarith [norm_nonneg (u i - u j), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_nonneg (3:ℝ)]

private def vote (u : Fin n → V) (i : Fin n) (x : V) :=
  share (fun k => ⟪direction x, u k⟫) i

private lemma valid_vote {u : Fin n → V} (hu : frame u) : response (vote u) := by
  have hm (i : Fin n) : Measurable (fun x => win (fun k => ⟪direction x, u k⟫) i) := by
    apply Measurable.ite _ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (proj_meas _) (proj_meas _)
  exact ⟨fun i => (hm i).div (Finset.measurable_fun_sum _ fun k _ => hm k),
    fun i x => div_nonneg (win_nn _ _) (Finset.sum_nonneg fun _ _ => win_nn _ _),
    fun x => share_sum _ (card_pos hu)⟩

private lemma prob_bound {Ω : Type} [MeasurableSpace Ω] {f : Fin n → Ω → ℝ}
    (hf : response f) (i : Fin n) (x : Ω) : |f i x| ≤ 1 := by
  rw [abs_of_nonneg (hf.2.1 _ _)]
  exact (Finset.single_le_sum (fun j _ => hf.2.1 j x)
    (Finset.mem_univ i)).trans_eq (hf.2.2 x)

private lemma prob_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Fin n → Ω → ℝ} (hf : response f) (i) :
    Integrable (f i) μ :=
  (integrable_const (1:ℝ)).mono' (hf.1 i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact prob_bound hf i x)

private lemma vote_mass {u : Fin n → V} (hu : frame u) (i : Fin n) :
    (∫ x, vote u i x ∂radial) = 1 / n := by
  have e (j : Fin n) : (∫ x, vote u j x ∂radial) = ∫ x, vote u i x ∂radial := by
    let L := (Submodule.span ℝ {u i - u j})ᗮ.reflection
    have h (k) : L (u k) = u (Equiv.swap i j k) := by
      by_cases hki : k = i
      · subst k
        rw [Equiv.swap_apply_left]
        exact Submodule.reflection_sub ((hu.2.1 i).trans (hu.2.1 j).symm)
      by_cases hkj : k = j
      · subst k
        rw [Equiv.swap_apply_right]
        have hl : L (u i) = u j := Submodule.reflection_sub ((hu.2.1 i).trans (hu.2.1 j).symm)
        exact (congrArg L hl.symm).trans (Submodule.reflection_reflection _ _)
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, frame_dot hu hki,
        frame_dot hu hkj, sub_self]
    rw [← rotate L (vote u j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : (fun k => ⟪direction (L x), u k⟫) =
        (fun k => ⟪direction x, u k⟫) ∘ Equiv.swap i j := by
      funext k
      rw [dir_map, Function.comp_apply, ← h]
      exact (congrArg (inner ℝ (L (direction x))) (Submodule.reflection_reflection _ (u k)).symm
        ).trans (L.inner_map_map _ _)
    change vote u j (L x) = vote u i x
    unfold vote
    rw [hx, share_perm, Equiv.swap_apply_right]
  have hi (j : Fin n) (_ : j ∈ Finset.univ) : Integrable (vote u j) radial :=
    prob_int (valid_vote hu) _
  have h := integral_finsetSum _ hi
  simp_rw [(valid_vote hu).2.2, e] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast (card_pos hu).ne')).mpr ((mul_comm _ _).trans h.symm)

private lemma sign_scaled (z d : V) (r : ℝ) (hr : 0 < r) (hz : z = 0 ∨ ‖z‖ = r) :
    (∫ x, sign ⟪direction x,z⟫ * ⟪direction x,d⟫ ∂radial) = ⟪z,d⟫ / (2*r) := by
  rcases hz with h|h
  · simp [h, sign]
  have unit : ‖r⁻¹ • z‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    h, inv_mul_cancel₀ hr.ne']
  have es (x : V) : sign ⟪direction x, r⁻¹ • z⟫ = sign ⟪direction x, z⟫ := by
    rw [inner_smul_right]
    simp [sign, inv_mul_lt_iff₀ hr, lt_inv_mul_iff₀ hr]
  have he := sign_moment _ d unit
  simp_rw [es, real_inner_smul_left] at he
  rw [he]
  ring

private def haarGain (n : ℕ) := (n : ℝ)^2 / (4 * (n-1:ℝ) * gap n)

/-- The odd part of the maximizing response is a sum of signed hemisphere tests. -/
private lemma vote_moment {u : Fin n → V} (hu : frame u) (i) (d : V) :
    (∫ x, vote u i x * ⟪direction x, d⟫ ∂radial) = haarGain n * ⟪u i,d⟫ / n := by
  let g := fun x => vote u i x * ⟪direction x, d⟫
  have ig : Integrable g radial :=
    int_proj_mul d ((valid_vote hu).1 i) (prob_bound (valid_vote hu) i)
  have ing : Integrable (fun x => g (-x)) radial := by
    have hm : Measurable fun x : V => vote u i (-x) :=
      ((valid_vote hu).1 i).comp measurable_neg
    simp only [g, show ∀ x : V, direction (-x) = -direction x by simp [direction],
      inner_neg_left, mul_neg]
    exact (int_proj_mul d hm fun x => prob_bound (valid_vote hu) i (-x)).neg
  let s := fun j x => sign ⟪direction x,u i - u j⟫ * ⟪direction x,d⟫
  have odd (x) : (g x + g (-x)) * ((n:ℝ)-1) = ∑ j, s j x := by
    let t := fun j => ⟪direction x,u j⟫
    have iden : (share t i - share (-t) i) * ((n:ℝ)-1) = ∑ j, sign (t i - t j) := by
      rcases hu.1 with rfl | rfl
      · rw [two_odd]; norm_num
      · rw [three_odd]; push_cast; ring
    have he : direction (-x) = -direction x := by simp [direction]
    simp only [s, g, vote, he, inner_neg_left, inner_sub_right, ← Finset.sum_mul]
    change (share t i * _ + share (-t) i * -⟪direction x,d⟫) * _ =
      (∑ j, sign (t i - t j)) * _
    rw [← iden]
    ring
  have hs (j : Fin n) (_ : j ∈ Finset.univ) : Integrable (s j) radial :=
    int_proj_mul _ (sign_meas _) fun _ => sign_bound _
  have hms (j : Fin n) : (∫ x, s j x ∂radial) = ⟪u i - u j,d⟫ / (2 * gap n) := by
    apply sign_scaled _ _ _ (gap_pos n)
    by_cases h : i = j
    · exact Or.inl (sub_eq_zero.mpr (congrArg u h))
    · exact Or.inr (frame_gap hu h)
  have en : (∫ x, g (-x) ∂radial) = ∫ x, g x ∂radial := rotate (LinearIsometryEquiv.neg ℝ) g
  have hi := congrArg (fun f : V → ℝ => ∫ x, f x ∂radial) (funext odd)
  rw [integral_mul_const, integral_add ig ing, en, integral_finsetSum _ hs] at hi
  simp_rw [hms, inner_sub_left] at hi
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_inner, hu.2.2, inner_zero_left, sub_zero] at hi
  have hn : 1 < (n : ℝ) := by rcases hu.1 with rfl|rfl <;> norm_num
  have h1 : 0 < (n:ℝ) - 1 := by linarith
  have h0 : 0 < (n:ℝ) := by linarith
  have hg := gap_pos n
  change (∫ x, g x ∂radial) = _
  unfold haarGain
  field_simp at hi ⊢
  linarith

private lemma haar_stats {u : Fin n → V} (hu : frame u) (i : Fin n) (c : ℝ) (d : V) :
    (∫ x, vote u i x * (c - ⟪direction x, d⟫) ∂radial) =
      (c - haarGain n * ⟪u i,d⟫) / n := by
  have hf := valid_vote hu
  simp_rw [mul_sub]
  rw [integral_sub ((prob_int hf i).mul_const _) (int_proj_mul _ (hf.1 i) (prob_bound hf i)),
    integral_mul_const, vote_mass hu, vote_moment hu]
  ring

private lemma haar_support {u : Fin n → V} (hu : frame u)
    (f : Fin n → V → ℝ) (hf : response f) :
    ∑ i, (∫ x, f i x * ⟪direction x,u i⟫ ∂radial) ≤ haarGain n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (card_pos hu).ne'
  have h (q : Fin n → V → ℝ) (hq : response q) (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => q i x * ⟪direction x,u i⟫) radial :=
    int_proj_mul _ (hq.1 i) (prob_bound hq i)
  have hv := valid_vote hu
  calc
    _ ≤ ∑ i, (∫ x, vote u i x * ⟪direction x,u i⟫ ∂radial) := by
      rw [← integral_finsetSum _ (h f hf), ← integral_finsetSum _ (h _ hv)]
      refine integral_mono (integrable_finsetSum _ (h f hf)) (integrable_finsetSum _ (h _ hv)) ?_
      intro x
      let t := fun i => ⟪direction x,u i⟫
      have : Nonempty (Fin n) := ⟨⟨0,card_pos hu⟩⟩
      obtain ⟨i, _, hm⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
      change ∑ j, f j x * t j ≤ ∑ j, share t j * t j
      rw [share_max t i (fun j => hm j (Finset.mem_univ _)) (card_pos hu)]
      calc
        _ ≤ ∑ j, f j x * t i := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hm j hj) (hf.2.1 j x)
        _ = t i := by rw [← Finset.sum_mul, hf.2.2, one_mul]
    _ = haarGain n := by
      simp_rw [vote_moment hu, real_inner_self_eq_norm_sq, hu.2.1]
      simp [mul_div_cancel₀ _ hn]

private lemma proj_support {u : Fin n → V} (hu : frame u) {R : ℝ} (hr : 0 ≤ R)
    (P : Fin n → ℝ → V → ℝ) (hp : P ∈ projective n R) :
    ∑ i, P i 0 (-u i) ≤ R * gap n / 2 := by
  let S := {A : Fin n → ℝ → V → ℝ | ∑ i, A i 0 (-u i) ≤ R * gap n / 2}
  have hconv : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    change ∑ i, (a • A + b • B) i 0 (-u i) ≤ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hA ha)
      (mul_le_mul_of_nonneg_left hB hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  change P ∈ S
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨z, hz, a, b, rfl⟩
  change ∑ i, relabel R z a b i 0 (-u i) ≤ _
  simp only [relabel, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, inner_neg_right]
  have h : ‖u a - u b‖ ≤ gap n := by
    by_cases hab : a = b
    · simpa [hab] using (gap_pos n).le
    · exact (frame_gap hu hab).le
  have he := real_inner_le_norm z (u a - u b)
  rw [inner_sub_right, hz, one_mul] at he
  linarith [mul_le_mul_of_nonneg_left (he.trans h) hr]

private def edge (R : ℝ) (u : Fin n → V) (a b : Fin n) :=
  relabel R ((gap n)⁻¹ • (u a - u b)) a b

private def edges (R : ℝ) (u : Fin n → V) : Fin n → ℝ → V → ℝ :=
  ∑ a, (n:ℝ)⁻¹ • ∑ b ∈ Finset.univ.erase a, ((n:ℝ)-1)⁻¹ • edge R u a b

private lemma edges_mem (R : ℝ) {u : Fin n → V} (hu : frame u) :
    edges R u ∈ projective n R := by
  have hn : 1 < n := by rcases hu.1 with rfl|rfl <;> decide
  have h1 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have h0 : 0 < (n:ℝ) := by linarith
  have hc : Convex ℝ (projective n R) := convex_convexHull _ _
  apply hc.sum_mem (fun _ _ => inv_nonneg.mpr h0.le)
  · simp [mul_inv_cancel₀ h0.ne']
  intro a _
  apply hc.sum_mem (fun _ _ => inv_nonneg.mpr h1.le)
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn.le, Nat.cast_one, mul_inv_cancel₀ h1.ne']
  intro b hb
  apply subset_convexHull
  refine ⟨_, ?_, a,b,rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (gap_pos _)),
    frame_gap hu (Finset.mem_erase.mp hb).1.symm, inv_mul_cancel₀ (gap_pos _).ne']

private lemma edges_stats (R : ℝ) {u : Fin n → V} (hu : frame u) (i : Fin n) (c : ℝ) (d : V) :
    edges R u i c d = (c - R * gap n / 2 * ⟪u i,d⟫) / n := by
  let t := fun a b => (c - R * ((gap n)⁻¹ * (⟪u a,d⟫ - ⟪u b,d⟫))) / 2
  have he (a b) : edge R u a b i c d =
      (if a = i then t a b else 0) + (if b = i then t b a else 0) := by
    simp only [edge, relabel, real_inner_smul_left, inner_sub_left, t]
    split_ifs <;> ring
  have hsum : ∑ a, ∑ b ∈ Finset.univ.erase a, edge R u a b i c d =
      2 * ((∑ b, t i b) - t i i) := by
    simp_rw [he, Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have ht : ∑ b, t i b = ((n:ℝ) * c -
      R * ((gap n)⁻¹ * ((n:ℝ) * ⟪u i,d⟫))) / 2 := by
    simp only [t, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner _ u d,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hu.2.2, inner_zero_left, sub_zero]
  simp only [edges, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum, ht, show t i i = c / 2 by simp [t]]
  rcases hu.1 with rfl | rfl
  · norm_num [gap]; ring
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    norm_num [gap]
    field_simp
    ring_nf
    simp [hs]
    ring

section Transform
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : V → Ω → ℝ) (R : ℝ)

private def works (P : Fin n → ℝ → V → ℝ) : Prop :=
  ∃ q : Fin n → Ω → ℝ, response q ∧
    ∀ (g : Ω → ℝ) (c : ℝ) (d : V), Measurable g → (∀ w, g w ∈ Set.Icc (0 : ℝ) 1) →
      (∫ w, g w ∂μ) = c →
      (∀ z, ‖z‖ = 1 → (∫ w, F z w * g w ∂μ) = (c - R * ⟪z,d⟫) / 2) →
      ∀ i, (∫ w, q i w * g w ∂μ) = P i c d

private lemma bounded_int (g : Ω → ℝ) (hg : Measurable g) (hb : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) :
    Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb w).1]
      exact (hb w).2)

private lemma prod_int (f g : Ω → ℝ) (hf : Measurable f) (h : ∀ w, |f w| ≤ 1)
    (hg : Measurable g) (hb : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun w => f w * g w) μ := by
  refine (bounded_int μ g hg hb).mono' (hf.mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb w).1]
  exact mul_le_of_le_one_left (hb w).1 (h w)

private lemma works_convex : Convex ℝ {P : Fin n → ℝ → V → ℝ | works μ F R P} := by
  rintro A ⟨q,hq,eq⟩ B ⟨p,hp,ep⟩ a b ha hb hab
  refine ⟨fun i w => a * q i w + b * p i w, ⟨?_,?_,?_⟩, ?_⟩
  · exact fun i => (measurable_const.mul (hq.1 i)).add (measurable_const.mul (hp.1 i))
  · exact fun i w => add_nonneg (mul_nonneg ha (hq.2.1 i w)) (mul_nonneg hb (hp.2.1 i w))
  · intro w
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2.2, hp.2.2,
      mul_one, mul_one, hab]
  intro g c d hg hbg hc hd i
  simp only [add_mul, mul_assoc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((prod_int μ _ _ (hq.1 i) (prob_bound hq i) hg hbg).const_mul a)
    ((prod_int μ _ _ (hp.1 i) (prob_bound hp i) hg hbg).const_mul b),
    integral_const_mul, integral_const_mul, eq _ _ _ hg hbg hc hd, ep _ _ _ hg hbg hc hd]

private lemma works_relabel (hF : ∀ z, ‖z‖ = 1 → Measurable (F z) ∧
    ∀ w, F z w ∈ Set.Icc (0:ℝ) 1) (z : V) (hz : ‖z‖ = 1) (a b : Fin n) :
    works μ F R (relabel R z a b) := by
  obtain ⟨hm,h⟩ := hF z hz
  let q := fun i w => (if a = i then F z w else 0) + (if b = i then 1 - F z w else 0)
  refine ⟨q, ⟨?_,?_,?_⟩, ?_⟩
  · intro i
    unfold q
    split_ifs <;> fun_prop
  · intro i w
    unfold q
    split_ifs <;> linarith [(h w).1, (h w).2]
  · intro w
    simp [q, Finset.sum_add_distrib]
  intro g c d hg hbg hc hd i
  have ig := bounded_int μ g hg hbg
  have ip := prod_int μ (F z) g hm
    (fun w => (abs_of_nonneg (h w).1).trans_le (h w).2) hg hbg
  have he := hd z hz
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [q, relabel, ha, hb, sub_mul, integral_sub ig ip, hc, he] <;> ring

end Transform

private lemma transfer_of_feasible {R v α : ℝ} (h : feasible R v α) : transfers R v α := by
  intro Ω _ μ _ F hF n u hu
  obtain ⟨f,P,hf,hp,he⟩ := h.2.2 u hu
  have hw : works μ F R P := by
    refine convexHull_min ?_ (works_convex μ F R) hp
    rintro _ ⟨z,hz,a,b,rfl⟩
    exact works_relabel μ F R hF z hz a b
  obtain ⟨q,hq,eq⟩ := hw
  refine ⟨f,q,hf,hq,?_⟩
  intro g c d hg hb hc hd i
  rw [eq g c d hg hb hc hd, he]

private def weight (R : ℝ) : ℝ :=
  ((1 + 2 * Real.sqrt 3)/4) / (R + (1 + 2 * Real.sqrt 3)/4)

private lemma gain_three : haarGain 3 = 3 * Real.sqrt 3 / 8 := by
  norm_num [haarGain, gap]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private lemma balanced {R : ℝ} (h : 0 < R) (hn : n = 2 ∨ n = 3) :
    (1 - weight R) * haarGain n + weight R * (R * gap n / 2) = U R := by
  rcases hn with rfl|rfl
  · norm_num [haarGain, gap, weight, U]
    field_simp
    ring
  · rw [gain_three]
    norm_num [gap, weight, U]
    field_simp
    ring_nf
    simp [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    ring

private lemma attain {R : ℝ} (hr : 0 < R) : feasible R (U R) (weight R) := by
  refine ⟨by unfold weight; positivity, ?_, ?_⟩
  · unfold weight
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  intro n u hu
  refine ⟨vote u, edges R u, valid_vote hu, edges_mem R hu, fun i c d => ?_⟩
  rw [haar_stats hu, edges_stats R hu, ← balanced hr hu.1]
  ring

private lemma bound {R v α : ℝ} (hr : 0 < R) (hf : feasible R v α)
    {u : Fin n → V} (hu : frame u) :
    v ≤ (1-α) * haarGain n + α * (R * gap n / 2) := by
  obtain ⟨f,P,hf',hp,e⟩ := hf.2.2 u hu
  have he (i) :
      (1-α) * (∫ x, f i x * ⟪direction x,u i⟫ ∂radial) + α * P i 0 (-u i) = v/n := by
    simpa only [inner_neg_right, zero_sub, neg_neg, real_inner_self_eq_norm_sq, hu.2.1,
      one_pow, mul_neg, mul_one] using e i 0 (-u i)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (card_pos hu).ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn] at hs
  exact hs.symm.trans_le (add_le_add
    (mul_le_mul_of_nonneg_left (haar_support hu f hf') (sub_nonneg.mpr hf.2.1))
    (mul_le_mul_of_nonneg_left (proj_support hu hr.le P hp) hf.1))

private lemma witnesses : (∃ u : Fin 2 → V, frame u) ∧ (∃ u : Fin 3 → V, frame u) := by
  let p : V := WithLp.toLp 2 ![1,0,0]
  let q : V := WithLp.toLp 2 ![-1/2,Real.sqrt 3/2,0]
  let r : V := WithLp.toLp 2 ![-1/2,-Real.sqrt 3/2,0]
  have hp : ‖p‖ = 1 := by norm_num [p, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hq : ‖q‖ = 1 := by
    norm_num [q, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hr : ‖r‖ = 1 := by
    norm_num [r, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨⟨![p,-p], Or.inl rfl, ?_, ?_⟩, ⟨![p,q,r], Or.inr rfl, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [hp]
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [hp,hq,hr]
  · ext i
    fin_cases i <;> norm_num [Fin.sum_univ_three, p,q,r]
    ring

private lemma upper {R : ℝ} (hlo : 55/100 ≤ R) (hhi : R ≤ 70/100)
    (v α : ℝ) (hf : feasible R v α) : v ≤ U R := by
  have hr : 0 < R := by linarith
  rcases le_total α (weight R) with ha|ha
  · obtain ⟨u,hu⟩ := witnesses.1
    refine (bound hr hf hu).trans ?_
    rw [← balanced hr hu.1]
    norm_num [haarGain, gap]
    nlinarith
  · obtain ⟨u,hu⟩ := witnesses.2
    refine (bound hr hf hu).trans ?_
    rw [← balanced hr hu.1, gain_three, show gap 3 = Real.sqrt 3 by simp [gap]]
    have h : R * Real.sqrt 3 / 2 ≤ 3 * Real.sqrt 3 / 8 := by
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith

end QubitLift
end

@[expose] public section
noncomputable section
namespace QubitLift
open MeasureTheory
open scoped RealInnerProductSpace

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
  have h := attain (R := R) (by linarith)
  exact ⟨radial_prob, fun c d => born c d, ⟨weight R, h, transfer_of_feasible h⟩, upper hlo hhi⟩

end QubitLift
