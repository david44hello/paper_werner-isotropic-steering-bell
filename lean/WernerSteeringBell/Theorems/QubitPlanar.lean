-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T10 — Sharp Planar Edge-Allocation Certificates for `U(R)` and `F(R)`
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

private lemma t10_edge_alloc_master (A v k b : ℝ) (x l : Fin 3 → ℝ)
    (hb : 0 < b) (hsumx : (∑ e : Fin 3, x e) = 1)
    (p_raw : Fin 3 → ℝ) (hp_sum : (∑ e : Fin 3, p_raw e) = b)
    (hH1 : ∀ e, 0 ≤ A * l e - v * x e + p_raw e * (l e - k))
    (hH2 : ∀ e, p_raw e < 0 → 0 ≤ A * l e - v * x e)
    (hH3a : ∀ e, k < l e → 1 / 3 < x e)
    (hH3b : ∀ e, k < l e → 0 ≤ A * l e - v * x e + (b / 2) * (l e - k)) :
    ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = b ∧
      ∀ e, 0 ≤ A * l e - v * x e + p e * (l e - k) := by
  have hzero_le : ∀ e, l e ≤ k → 0 ≤ A * l e - v * x e := by
    intro e hle
    by_cases hneg : p_raw e < 0
    · exact hH2 e hneg
    · push Not at hneg
      have h1 := hH1 e
      have h2 : p_raw e * (l e - k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hneg (by linarith)
      linarith
  let S := Finset.univ.filter (fun e : Fin 3 => k < l e)
  have hcard_le2 : S.card ≤ 2 := by
    by_contra hgt
    have hcard3 : S.card = 3 := by
      have hle3 : S.card ≤ 3 := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 3)) _
      omega
    have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard3)
    have hall : ∀ e : Fin 3, k < l e := fun e => by
      have hm : e ∈ S := by rw [hEq]; exact Finset.mem_univ e
      exact (Finset.mem_filter.mp hm).2
    have hgt1 : (1 : ℝ) < ∑ e : Fin 3, x e := by
      rw [Fin.sum_univ_three]
      linarith [hH3a 0 (hall 0), hH3a 1 (hall 1), hH3a 2 (hall 2)]
    linarith
  by_cases hS0 : S.card = 0
  · have hall_le : ∀ e : Fin 3, l e ≤ k := by
      intro e; by_contra hlt; push Not at hlt
      have hm : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, hm⟩
      omega
    let p_pos : Fin 3 → ℝ := fun e => max 0 (p_raw e)
    have hsum_pos : b ≤ ∑ e : Fin 3, p_pos e := by
      calc b = ∑ e : Fin 3, p_raw e := hp_sum.symm
        _ ≤ ∑ e : Fin 3, p_pos e := Finset.sum_le_sum (fun e _ => le_max_right _ _)
    have hsum_pos_gt : 0 < ∑ e : Fin 3, p_pos e := lt_of_lt_of_le hb hsum_pos
    let scale : ℝ := b / ∑ e : Fin 3, p_pos e
    have hscale_nn : 0 ≤ scale := div_nonneg (le_of_lt hb) (le_of_lt hsum_pos_gt)
    have hscale_le1 : scale ≤ 1 := (div_le_one hsum_pos_gt).mpr hsum_pos
    refine ⟨fun e => scale * p_pos e, fun e => mul_nonneg hscale_nn (le_max_left _ _), ?_, ?_⟩
    · rw [← Finset.mul_sum]; exact div_mul_cancel₀ b (ne_of_gt hsum_pos_gt)
    · intro e
      have hle_pos : scale * p_pos e ≤ p_pos e := mul_le_of_le_one_left (le_max_left _ _) hscale_le1
      have hfeas_pos : 0 ≤ A * l e - v * x e + p_pos e * (l e - k) := by
        dsimp only [p_pos]
        by_cases hneg : p_raw e < 0
        · rw [max_eq_left (le_of_lt hneg), zero_mul, add_zero]; exact hH2 e hneg
        · push Not at hneg; rw [max_eq_right hneg]; exact hH1 e
      have hmono : p_pos e * (l e - k) ≤ (scale * p_pos e) * (l e - k) :=
        mul_le_mul_of_nonpos_right hle_pos (by linarith [hall_le e])
      linarith
  · by_cases hS1 : S.card = 1
    · rcases Finset.card_eq_one.mp hS1 with ⟨e0, hSe0⟩
      have hm0 : e0 ∈ S := by rw [hSe0]; exact Finset.mem_singleton_self e0
      have he0_gt : k < l e0 := (Finset.mem_filter.mp hm0).2
      have hother_le : ∀ e : Fin 3, e ≠ e0 → l e ≤ k := by
        intro e hne; by_contra hlt; push Not at hlt
        have hm : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩
        rw [hSe0, Finset.mem_singleton] at hm; exact hne hm
      refine ⟨fun e => if e = e0 then b else 0, ?_, ?_, ?_⟩
      · intro e; dsimp only; split_ifs <;> linarith
      · simp
      · intro e; dsimp only
        by_cases he : e = e0
        · subst he; simp only [↓reduceIte]
          have h1 := hH3b e he0_gt
          have h2 : (b / 2) * (l e - k) ≤ b * (l e - k) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        · simp only [he, ↓reduceIte, zero_mul, add_zero]
          exact hzero_le e (hother_le e he)
    · have hS2 : S.card = 2 := by omega
      have hcomp_card : Sᶜ.card = 1 := by
        have h := Finset.card_compl S; simp only [Fintype.card_fin] at h; omega
      rcases Finset.card_eq_one.mp hcomp_card with ⟨e0, hce0⟩
      have he0_le : l e0 ≤ k := by
        have hm : e0 ∉ S := Finset.mem_compl.mp (by rw [hce0]; exact Finset.mem_singleton_self e0)
        by_contra hlt; push Not at hlt
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hlt⟩)
      have hother_gt : ∀ e : Fin 3, e ≠ e0 → k < l e := by
        intro e hne; by_contra hle
        have hm : e ∈ Sᶜ := Finset.mem_compl.mpr (fun h => hle (Finset.mem_filter.mp h).2)
        rw [hce0, Finset.mem_singleton] at hm; exact hne hm
      refine ⟨fun e => if e = e0 then 0 else b / 2, ?_, ?_, ?_⟩
      · intro e; dsimp only; split_ifs <;> linarith
      · rw [Fin.sum_univ_three]; fin_cases e0 <;> simp
      · intro e; dsimp only
        by_cases he : e = e0
        · subst he; simp only [↓reduceIte, zero_mul, add_zero]; exact hzero_le e he0_le
        · simp only [he, ↓reduceIte]; exact hH3b e (hother_gt e he)

private lemma t10_sin_taylor_lb (x : ℝ) :
    gCircle x - Real.sqrt 3 / 2 ≥
      (Real.pi / 2) * (x - 1 / 3) * (1 - Real.pi * (x - 1 / 3)) := by
  let u := Real.pi * (x - 1 / 3)
  have hg : gCircle x = (Real.sqrt 3 / 2) * Real.cos u + (1 / 2) * Real.sin u := by
    unfold gCircle
    have harg : Real.pi * x = Real.pi / 3 + u := by dsimp only [u]; ring
    rw [harg, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
  rw [hg, show (Real.pi / 2) * (x - 1 / 3) * (1 - Real.pi * (x - 1 / 3)) =
      (1 / 2) * u * (1 - u) by dsimp only [u]; ring, ge_iff_le]
  let φ : ℝ → ℝ := fun t => (Real.sqrt 3 / 2) * (Real.cos t - 1) + (1 / 2) * Real.sin t -
      (1 / 2) * t + (1 / 2) * t ^ 2
  let φ' : ℝ → ℝ := fun t => -(Real.sqrt 3 / 2) * Real.sin t + (1 / 2) * Real.cos t - 1 / 2 + t
  have hderiv1 : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cos t).sub_const 1).const_mul (Real.sqrt 3 / 2)
    have h2 := (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    have h3 := (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    have h4 := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    have h5 := ((h1.add h2).sub h3).add h4
    refine h5.congr_deriv ?_
    dsimp only [φ']; ring
  have hderiv2 : ∀ t, HasDerivAt φ' (1 - Real.sin (t + Real.pi / 3)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).const_mul (-(Real.sqrt 3 / 2))
    have h2 := (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
    have h3 := ((h1.add h2).sub_const (1 / 2 : ℝ)).add (hasDerivAt_id t)
    refine h3.congr_deriv ?_
    rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  have hφ'_mono : Monotone φ' := by
    apply monotone_of_deriv_nonneg (fun t => (hderiv2 t).differentiableAt)
    intro t; rw [(hderiv2 t).deriv]; linarith [Real.sin_le_one (t + Real.pi / 3)]
  have hφ'0 : φ' 0 = 0 := by dsimp only [φ']; simp
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
  have hφ_nn : 0 ≤ φ u := by
    by_cases hu : 0 ≤ u
    · have hmono : MonotoneOn φ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun t _ => (hderiv1 t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt
        · intro t ht; rw [(hderiv1 t).deriv, ← hφ'0]
          exact hφ'_mono (le_of_lt (by simpa using ht))
      rw [← hφ0]; exact hmono le_rfl hu hu
    · push Not at hu
      have hanti : AntitoneOn φ (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hderiv1 t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt
        · intro t ht; rw [(hderiv1 t).deriv, ← hφ'0]
          exact hφ'_mono (le_of_lt (by simpa using ht))
      rw [← hφ0]; exact hanti (le_of_lt hu) le_rfl (le_of_lt hu)
  dsimp only [φ] at hφ_nn; linarith

private lemma t10_gCircle_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) gCircle := by
  have hderiv1 : ∀ x, HasDerivAt gCircle (Real.pi * Real.cos (Real.pi * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    exact h.congr_deriv (by ring)
  have hanti : AntitoneOn (deriv gCircle) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hderiv1 x).deriv, (hderiv1 y).deriv]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
    exact Real.antitoneOn_cos
      ⟨by nlinarith [hx'.1, Real.pi_pos], by nlinarith [hx'.2, Real.pi_pos]⟩
      ⟨by nlinarith [hy'.1, Real.pi_pos], by nlinarith [hy'.2, Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left hxy (le_of_lt Real.pi_pos))
  exact hanti.concaveOn_of_deriv (convex_Icc 0 (1 / 2))
    (fun x _ => (hderiv1 x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv1 x).differentiableAt.differentiableWithinAt)

private lemma t10_gRed_eq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    gRed x = 2 * Real.sin (Real.pi * x / 2) / Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) := by
  unfold gRed
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hcos : Real.cos (Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x / 2)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * x / 2)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at h
    linarith
  rw [hcos]
  have hnum : 2 * (1 - (1 - 2 * (Real.sin (Real.pi * x / 2)) ^ 2)) =
      (2 * Real.sin (Real.pi * x / 2)) ^ 2 := by ring
  have hden : 2 - (1 - 2 * (Real.sin (Real.pi * x / 2)) ^ 2) =
      1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2 := by ring
  rw [hnum, hden, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]

private lemma t10_gRed_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t => 2 * Real.sin (Real.pi * t / 2) /
        Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2))
      (Real.pi * Real.cos (Real.pi * x / 2) /
        ((1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) *
          Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2))) x := by
  have hw_pos : 0 < 1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2 := by positivity
  have harg : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) x := by
    simpa using (((hasDerivAt_id x).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  have hs : HasDerivAt (fun t => Real.sin (Real.pi * t / 2))
      (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) x :=
    harg.sin
  have hnum : HasDerivAt (fun t => 2 * Real.sin (Real.pi * t / 2))
      (Real.pi * Real.cos (Real.pi * x / 2)) x :=
    (hs.const_mul 2).congr_deriv (by ring)
  have hw : HasDerivAt (fun t => 1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2)
      (2 * Real.pi * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2)) x :=
    (((hs.pow 2).const_mul 2).const_add 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun t => Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2))
      (Real.pi * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) /
        Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2)) x :=
    (hw.sqrt (ne_of_gt hw_pos)).congr_deriv (by ring)
  have hq := hnum.div hden (ne_of_gt (Real.sqrt_pos.mpr hw_pos))
  refine hq.congr_deriv ?_
  have hsq : Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) ^ 2 =
      1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2 := Real.sq_sqrt (le_of_lt hw_pos)
  have hrt_ne : Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hw_pos)
  field_simp [hrt_ne, ne_of_gt hw_pos]
  rw [hsq]; ring

private lemma t10_gRed_exp_lb (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    gRed x - Real.sqrt (2 / 3) ≥
      (Real.pi * Real.sqrt 2 / 3) * (1 - Real.exp (-4 * (x - 1 / 3))) / 4 := by
  let f : ℝ → ℝ := fun t => 2 * Real.sin (Real.pi * t / 2) /
      Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2)
  let f' : ℝ → ℝ := fun t => Real.pi * Real.cos (Real.pi * t / 2) /
      ((1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) *
        Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2))
  have hf_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), gRed t = f t := fun t ht => t10_gRed_eq t ht.1 ht.2
  have hf13 : f (1 / 3) = Real.sqrt (2 / 3) := by
    rw [← hf_eq (1 / 3) (by norm_num)]
    unfold gRed
    rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hf'13 : f' (1 / 3) = Real.pi * Real.sqrt 2 / 3 := by
    dsimp only [f']
    rw [show Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 by ring,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    rw [show (1 + 2 * (1 / 2 : ℝ) ^ 2) = 3 / 2 by norm_num]
    have hrt : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hrt32_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    field_simp [ne_of_gt hrt32_pos]
    nlinarith [hrt, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmono_fe : MonotoneOn (fun t => f' t * Real.exp (4 * t)) (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hderiv_fe : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun y => f' y * Real.exp (4 * y))
          (Real.exp (4 * t) * Real.pi *
            (4 * Real.cos (Real.pi * t / 2) * (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) -
              (Real.pi / 2) * Real.sin (Real.pi * t / 2) *
                (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2 +
                  6 * (Real.cos (Real.pi * t / 2)) ^ 2)) /
            ((1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) ^ 2 *
              Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2))) t := by
      intro t _
      have hw_pos : 0 < 1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2 := by positivity
      have harg : HasDerivAt (fun y : ℝ => Real.pi * y / 2) (Real.pi / 2) t := by
        simpa using (((hasDerivAt_id t).const_mul Real.pi).div_const 2).congr_deriv (by ring)
      have hs : HasDerivAt (fun y => Real.sin (Real.pi * y / 2))
          (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) t :=
        (Real.hasDerivAt_sin _).comp t harg
      have hc : HasDerivAt (fun y => Real.cos (Real.pi * y / 2))
          (-Real.sin (Real.pi * t / 2) * (Real.pi / 2)) t :=
        (Real.hasDerivAt_cos _).comp t harg
      have hw : HasDerivAt (fun y => 1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2)
          (2 * Real.pi * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2)) t :=
        (((hs.pow 2).const_mul 2).const_add 1).congr_deriv (by ring)
      have hsqrt_w : HasDerivAt (fun y => Real.sqrt (1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2))
          (Real.pi * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) /
            Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2)) t :=
        (hw.sqrt (ne_of_gt hw_pos)).congr_deriv (by ring)
      have hden : HasDerivAt (fun y => (1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2) *
            Real.sqrt (1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2))
          (3 * Real.pi * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) *
            Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2)) t := by
        refine (hw.mul hsqrt_w).congr_deriv ?_
        have hrt_ne : Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hw_pos)
        field_simp [hrt_ne]
        rw [Real.sq_sqrt (le_of_lt hw_pos)]; ring
      have hden_ne : (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) *
          Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) ≠ 0 :=
        mul_ne_zero (ne_of_gt hw_pos) (ne_of_gt (Real.sqrt_pos.mpr hw_pos))
      have hf'_d := (hc.const_mul Real.pi).div hden hden_ne
      have hlin4 : HasDerivAt (fun y : ℝ => 4 * y) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      have hexp_d : HasDerivAt (fun y => Real.exp (4 * y)) (4 * Real.exp (4 * t)) t :=
        ((Real.hasDerivAt_exp (4 * t)).comp t hlin4).congr_deriv (by ring)
      have hprod := hf'_d.mul hexp_d
      refine hprod.congr_deriv ?_
      have hrt_ne : Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hw_pos)
      dsimp only [Pi.div_apply]
      field_simp [hrt_ne, ne_of_gt hw_pos]
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t ht => (hderiv_fe t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_fe t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hderiv_fe t htI).deriv]
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt Real.pi_pos))
      set u := Real.sin (Real.pi * t / 2)
      set c := Real.cos (Real.pi * t / 2)
      have hu_nn : 0 ≤ u :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [htI.1, Real.pi_pos])
          (by nlinarith [htI.2, Real.pi_pos])
      have hc_nn : 0 ≤ c :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [htI.1, Real.pi_pos], by nlinarith [htI.2, Real.pi_pos]⟩
      have hu_le : u ≤ Real.sqrt 2 / 2 := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [htI.1, Real.pi_pos])
          (by nlinarith [htI.2, Real.pi_pos]) (by nlinarith [htI.2, Real.pi_pos])
      have hu2_le : 2 * u ^ 2 ≤ 1 := by
        have hsq : u ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
        have : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      have hsc : u ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have hpoly : 2 * u * (1 + 2 * u ^ 2 + 6 * c ^ 2) ≤ 5 * c * (1 + 2 * u ^ 2) := by
        have hsq_ineq : (2 * u * (1 + 2 * u ^ 2 + 6 * c ^ 2)) ^ 2 ≤
            (5 * c * (1 + 2 * u ^ 2)) ^ 2 := by
          have hc2 : c ^ 2 = 1 - u ^ 2 := by linarith
          have hfact : (5 * c * (1 + 2 * u ^ 2)) ^ 2 - (2 * u * (1 + 2 * u ^ 2 + 6 * c ^ 2)) ^ 2 =
              (1 - 2 * u ^ 2) * (82 * u ^ 4 - 71 * u ^ 2 + 25) := by
            have h1 : (5 * c * (1 + 2 * u ^ 2)) ^ 2 = 25 * c ^ 2 * (1 + 2 * u ^ 2) ^ 2 := by ring
            rw [h1, hc2]; ring
          have hquad : 0 ≤ 82 * u ^ 4 - 71 * u ^ 2 + 25 := by nlinarith [sq_nonneg (164 * u ^ 2 - 71)]
          nlinarith [hfact, hquad, hu2_le]
        have hlhs_nn : 0 ≤ 2 * u * (1 + 2 * u ^ 2 + 6 * c ^ 2) := by positivity
        have hrhs_nn : 0 ≤ 5 * c * (1 + 2 * u ^ 2) := by positivity
        nlinarith
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hterm_nn : 0 ≤ u * (1 + 2 * u ^ 2 + 6 * c ^ 2) := by positivity
      nlinarith
  let G : ℝ → ℝ := fun t => f t - f' (1 / 3) * (1 - Real.exp (-4 * (t - 1 / 3))) / 4
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt G (f' t - f' (1 / 3) * Real.exp (-4 * (t - 1 / 3))) t := by
    intro t _
    have h1 := t10_gRed_hasDerivAt t
    have ha : HasDerivAt (fun y : ℝ => -4 * (y - 1 / 3)) (-4) t := by
      simpa using (((hasDerivAt_id t).sub_const (1 / 3 : ℝ)).const_mul (-4 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => Real.exp (-4 * (y - 1 / 3)))
        (-4 * Real.exp (-4 * (t - 1 / 3))) t :=
      ((Real.hasDerivAt_exp _).comp t ha).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y => f' (1 / 3) * (1 - Real.exp (-4 * (y - 1 / 3))) / 4)
        (f' (1 / 3) * Real.exp (-4 * (t - 1 / 3))) t :=
      (((h2.const_sub 1).const_mul (f' (1 / 3))).div_const 4).congr_deriv (by ring)
    exact h1.sub h3
  have hG13 : G (1 / 3) = Real.sqrt (2 / 3) := by dsimp only [G]; rw [hf13]; norm_num
  have hGx : Real.sqrt (2 / 3) ≤ G x := by
    rw [← hG13]
    by_cases hx13 : 1 / 3 ≤ x
    · have hmono : MonotoneOn G (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun t ht => (hG_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hG_deriv t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          rw [(hG_deriv t ⟨by linarith [htI.1], htI.2⟩).deriv]
          have hm := hmono_fe (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 (1 / 2))
            ⟨by linarith [htI.1], htI.2⟩ htI.1
          have hmul := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (-4 * t))
          have h1 : f' t * Real.exp (4 * t) * Real.exp (-4 * t) = f' t := by
            rw [mul_assoc, ← Real.exp_add]; simp
          have h2 : f' (1 / 3) * Real.exp (4 * (1 / 3)) * Real.exp (-4 * t) =
              f' (1 / 3) * Real.exp (-4 * (t - 1 / 3)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h1, h2] at hmul; linarith
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx13, hx1⟩ hx13
    · push Not at hx13
      have hanti : AntitoneOn G (Set.Icc (0 : ℝ) (1 / 3)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun t ht => (hG_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hG_deriv t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          rw [(hG_deriv t ⟨htI.1, by linarith [htI.2]⟩).deriv]
          have hm := hmono_fe ⟨htI.1, by linarith [htI.2]⟩
            (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 (1 / 2)) htI.2
          have hmul := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (-4 * t))
          have h1 : f' t * Real.exp (4 * t) * Real.exp (-4 * t) = f' t := by
            rw [mul_assoc, ← Real.exp_add]; simp
          have h2 : f' (1 / 3) * Real.exp (4 * (1 / 3)) * Real.exp (-4 * t) =
              f' (1 / 3) * Real.exp (-4 * (t - 1 / 3)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h1, h2] at hmul; linarith
      exact hanti ⟨hx0, le_of_lt hx13⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt hx13)
  rw [hf_eq x ⟨hx0, hx1⟩, ge_iff_le]
  dsimp only [G] at hGx; rw [hf'13] at hGx; linarith

private lemma t10_gRed_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) gRed := by
  let f : ℝ → ℝ := fun t => 2 * Real.sin (Real.pi * t / 2) /
      Real.sqrt (1 + 2 * (Real.sin (Real.pi * t / 2)) ^ 2)
  have hanti : AntitoneOn (deriv f) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(t10_gRed_hasDerivAt x).deriv, (t10_gRed_hasDerivAt y).deriv]
    have hcos_le : Real.cos (Real.pi * y / 2) ≤ Real.cos (Real.pi * x / 2) :=
      Real.antitoneOn_cos
        ⟨by nlinarith [hx'.1, Real.pi_pos], by nlinarith [hx'.2, Real.pi_pos]⟩
        ⟨by nlinarith [hy'.1, Real.pi_pos], by nlinarith [hy'.2, Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos])
    have hcos_x_nn : 0 ≤ Real.cos (Real.pi * x / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hx'.1, Real.pi_pos], by nlinarith [hx'.2, Real.pi_pos]⟩
    have hsin_le : Real.sin (Real.pi * x / 2) ≤ Real.sin (Real.pi * y / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hx'.1, Real.pi_pos])
        (by nlinarith [hy'.2, Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx'.1, Real.pi_pos]) (by nlinarith [hx'.2, Real.pi_pos])
    have hw_le : 1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2 ≤
        1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2 := by
      nlinarith [pow_le_pow_left₀ hsin_nn hsin_le 2]
    have hden_le : (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) *
          Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) ≤
        (1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2) *
          Real.sqrt (1 + 2 * (Real.sin (Real.pi * y / 2)) ^ 2) :=
      mul_le_mul hw_le (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _)
        (by linarith [sq_nonneg (Real.sin (Real.pi * y / 2))])
    have hden_pos : 0 < (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) *
        Real.sqrt (1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2) := by
      have hw_pos : 0 < 1 + 2 * (Real.sin (Real.pi * x / 2)) ^ 2 := by
        linarith [sq_nonneg (Real.sin (Real.pi * x / 2))]
      exact mul_pos hw_pos (Real.sqrt_pos.mpr hw_pos)
    exact div_le_div₀ (mul_nonneg (le_of_lt Real.pi_pos) hcos_x_nn)
      (mul_le_mul_of_nonneg_left hcos_le (le_of_lt Real.pi_pos))
      hden_pos hden_le
  have hconc_f : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) f :=
    hanti.concaveOn_of_deriv (convex_Icc 0 (1 / 2))
      (fun t _ => (t10_gRed_hasDerivAt t).continuousAt.continuousWithinAt)
      (fun t _ => (t10_gRed_hasDerivAt t).differentiableAt.differentiableWithinAt)
  refine ⟨convex_Icc 0 (1 / 2), fun x hx y hy a b ha hb hab => ?_⟩
  have hmem : a • x + b • y ∈ Set.Icc (0 : ℝ) (1 / 2) := (convex_Icc 0 (1 / 2)) hx hy ha hb hab
  rw [t10_gRed_eq x hx.1 hx.2, t10_gRed_eq y hy.1 hy.2, t10_gRed_eq _ hmem.1 hmem.2]
  exact hconc_f.2 hx hy ha hb hab

private lemma t10_exp_coth_bounds (z : ℝ) (_hz1 : -1 / 3 ≤ z) (hz2 : z ≤ 1 / 6) :
    (1 + (9 / 4 : ℝ) * z) * (1 - Real.exp (-4 * z)) ≥ 4 * z := by
  by_cases hz : 0 ≤ z
  · set u := 2 * z
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : u ≤ 1 / 3 := by dsimp only [u]; linarith
    let ψ : ℝ → ℝ := fun t => (1 + t ^ 2 / 3) * (Real.exp (2 * t) - 1) - t * (Real.exp (2 * t) + 1)
    let ψ' : ℝ → ℝ := fun t =>
      Real.exp (2 * t) * (1 - 4 * t / 3 + 2 * t ^ 2 / 3) - (1 + 2 * t / 3)
    let ψ'' : ℝ → ℝ := fun t =>
      Real.exp (2 * t) * (2 / 3 - 4 * t / 3 + 4 * t ^ 2 / 3) - 2 / 3
    have hd_exp2 : ∀ t : ℝ, HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (2 * Real.exp (2 * t)) t := by
      intro t
      have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact ((Real.hasDerivAt_exp (2 * t)).comp t hlin).congr_deriv (by ring)
    have hd1 : ∀ t, HasDerivAt ψ (ψ' t) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 3) (2 * t / 3) t :=
        (((hasDerivAt_pow 2 t).div_const 3).const_add 1).congr_deriv (by ring)
      have hA := h1.mul ((hd_exp2 t).sub_const 1)
      have hB := (hasDerivAt_id t).mul ((hd_exp2 t).add_const 1)
      exact (hA.sub hB).congr_deriv (by dsimp only [ψ', id]; ring)
    have hd2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := by
      intro t
      have hp : HasDerivAt (fun y : ℝ => 1 - 4 * y / 3 + 2 * y ^ 2 / 3) (-4 / 3 + 4 * t / 3) t := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - 4 * y / 3) (-4 / 3) t := by
          simpa using ((((hasDerivAt_id t).const_mul (4 : ℝ)).div_const 3).const_sub 1).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 / 3) (4 * t / 3) t :=
          (((hasDerivAt_pow 2 t).const_mul 2).div_const 3).congr_deriv (by ring)
        exact (h1.add h2).congr_deriv (by ring)
      have hq : HasDerivAt (fun y : ℝ => 1 + 2 * y / 3) (2 / 3) t := by
        simpa using ((((hasDerivAt_id t).const_mul (2 : ℝ)).div_const 3).const_add 1).congr_deriv (by ring)
      exact (((hd_exp2 t).mul hp).sub hq).congr_deriv (by dsimp only [ψ'']; ring)
    have hd3 : ∀ t, HasDerivAt ψ'' (Real.exp (2 * t) * (8 * t ^ 2 / 3)) t := by
      intro t
      have hp : HasDerivAt (fun y : ℝ => 2 / 3 - 4 * y / 3 + 4 * y ^ 2 / 3) (-4 / 3 + 8 * t / 3) t := by
        have h1 : HasDerivAt (fun y : ℝ => 2 / 3 - 4 * y / 3) (-4 / 3) t := by
          simpa using ((((hasDerivAt_id t).const_mul (4 : ℝ)).div_const 3).const_sub (2 / 3 : ℝ)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => 4 * y ^ 2 / 3) (8 * t / 3) t :=
          (((hasDerivAt_pow 2 t).const_mul 4).div_const 3).congr_deriv (by ring)
        exact (h1.add h2).congr_deriv (by ring)
      exact (((hd_exp2 t).mul hp).sub_const (2 / 3 : ℝ)).congr_deriv (by ring)
    have hψ''_nn : ∀ t, 0 ≤ t → 0 ≤ ψ'' t := by
      intro t ht
      have hmono : MonotoneOn ψ'' (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun y _ => (hd3 y).continuousAt.continuousWithinAt
        · exact fun y _ => (hd3 y).differentiableAt.differentiableWithinAt
        · intro y _; rw [(hd3 y).deriv]; positivity
      have h0 : ψ'' 0 = 0 := by dsimp only [ψ'']; norm_num
      rw [← h0]; exact hmono le_rfl ht ht
    have hψ'_nn : ∀ t, 0 ≤ t → 0 ≤ ψ' t := by
      intro t ht
      have hmono : MonotoneOn ψ' (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun y _ => (hd2 y).continuousAt.continuousWithinAt
        · exact fun y _ => (hd2 y).differentiableAt.differentiableWithinAt
        · intro y hy; rw [(hd2 y).deriv]; exact hψ''_nn y (le_of_lt (by simpa using hy))
      have h0 : ψ' 0 = 0 := by dsimp only [ψ']; norm_num
      rw [← h0]; exact hmono le_rfl ht ht
    have hψ_nn : 0 ≤ ψ u := by
      have hmono : MonotoneOn ψ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun y _ => (hd1 y).continuousAt.continuousWithinAt
        · exact fun y _ => (hd1 y).differentiableAt.differentiableWithinAt
        · intro y hy; rw [(hd1 y).deriv]; exact hψ'_nn y (le_of_lt (by simpa using hy))
      have h0 : ψ 0 = 0 := by dsimp only [ψ]; norm_num
      rw [← h0]; exact hmono le_rfl hu0 hu0
    have hmul := mul_nonneg hψ_nn (Real.exp_nonneg (-2 * u))
    have hbound1 : 2 * u ≤ (1 + u + u ^ 2 / 3) * (1 - Real.exp (-2 * u)) := by
      dsimp only [ψ] at hmul
      have hcancel : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
        rw [← Real.exp_add]; simp
      have hrew : ((1 + u ^ 2 / 3) * (Real.exp (2 * u) - 1) - u * (Real.exp (2 * u) + 1)) *
          Real.exp (-2 * u) =
          (1 + u + u ^ 2 / 3) * (1 - Real.exp (-2 * u)) - 2 * u := by
        calc ((1 + u ^ 2 / 3) * (Real.exp (2 * u) - 1) - u * (Real.exp (2 * u) + 1)) *
              Real.exp (-2 * u)
            = (1 + u ^ 2 / 3) * (Real.exp (2 * u) * Real.exp (-2 * u) - Real.exp (-2 * u)) -
              u * (Real.exp (2 * u) * Real.exp (-2 * u) + Real.exp (-2 * u)) := by ring
          _ = (1 + u ^ 2 / 3) * (1 - Real.exp (-2 * u)) - u * (1 + Real.exp (-2 * u)) := by
              rw [hcancel]
          _ = (1 + u + u ^ 2 / 3) * (1 - Real.exp (-2 * u)) - 2 * u := by ring
      linarith
    have h1me_nn : 0 ≤ 1 - Real.exp (-2 * u) := by
      linarith [Real.exp_le_one_iff.mpr (show -2 * u ≤ 0 by linarith)]
    have hcoef : 1 + u + u ^ 2 / 3 ≤ 1 + (9 / 4 : ℝ) * z := by dsimp only [u]; nlinarith
    have h2u : -2 * u = -4 * z := by dsimp only [u]; ring
    rw [ge_iff_le, ← h2u]
    have hstep := mul_le_mul_of_nonneg_right hcoef h1me_nn
    dsimp only [u] at hbound1 ⊢; linarith
  · push Not at hz
    set t := -2 * z
    have ht0 : 0 < t := by dsimp only [t]; linarith
    let φ : ℝ → ℝ := fun y => (y - 1) * Real.exp (2 * y) + (y + 1)
    let φ' : ℝ → ℝ := fun y => (2 * y - 1) * Real.exp (2 * y) + 1
    have hd_exp2 : ∀ y : ℝ, HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * y)) y := by
      intro y
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y := by simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      exact ((Real.hasDerivAt_exp (2 * y)).comp y hlin).congr_deriv (by ring)
    have hd1 : ∀ y, HasDerivAt φ (φ' y) y := by
      intro y
      have h1 := ((hasDerivAt_id y).sub_const 1).mul (hd_exp2 y)
      have h2 := (hasDerivAt_id y).add_const 1
      exact (h1.add h2).congr_deriv (by dsimp only [φ', id]; ring)
    have hd2 : ∀ y, HasDerivAt φ' (4 * y * Real.exp (2 * y)) y := by
      intro y
      have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 y := by
        simpa using (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring)
      exact ((hlin.mul (hd_exp2 y)).add_const 1).congr_deriv (by ring)
    have hφ'_nn : ∀ y, 0 ≤ y → 0 ≤ φ' y := by
      intro y hy
      have hmono : MonotoneOn φ' (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun s _ => (hd2 s).continuousAt.continuousWithinAt
        · exact fun s _ => (hd2 s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [(hd2 s).deriv]
          have hs0 : 0 ≤ s := le_of_lt (by simpa using hs); positivity
      have h0 : φ' 0 = 0 := by dsimp only [φ']; norm_num
      rw [← h0]; exact hmono le_rfl hy hy
    have hφ_nn : 0 ≤ φ t := by
      have hmono : MonotoneOn φ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun s _ => (hd1 s).continuousAt.continuousWithinAt
        · exact fun s _ => (hd1 s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [(hd1 s).deriv]; exact hφ'_nn s (le_of_lt (by simpa using hs))
      have h0 : φ 0 = 0 := by dsimp only [φ]; norm_num
      rw [← h0]; exact hmono le_rfl (le_of_lt ht0) (le_of_lt ht0)
    have hexp_ge1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have h2t : -4 * z = 2 * t := by dsimp only [t]; ring
    rw [ge_iff_le, h2t]
    dsimp only [φ] at hφ_nn
    have h1 : (1 - t) * (Real.exp (2 * t) - 1) ≤ 2 * t := by linarith
    have h2 : (1 + (9 / 4 : ℝ) * z) * (Real.exp (2 * t) - 1) ≤ (1 - t) * (Real.exp (2 * t) - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      dsimp only [t]; linarith
    have hz_eq : 4 * z = -2 * t := by dsimp only [t]; ring
    linarith

private lemma t10_part1_U (R : ℝ) (hR1 : 55 / 100 ≤ R) (hR2 : R ≤ 70 / 100) :
    (∀ v t : ℝ, 0 ≤ t →
      (1 + t) * v ≤ 1 / 2 + t * R →
      (1 + t) * v ≤ 3 * Real.sqrt 3 / 8 + t * R * (Real.sqrt 3 / 2) →
      v ≤ elevU R) ∧
    (∀ x : Fin 3 → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) → (∑ e, x e) = 1 →
      ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bTr ∧
        ∀ e, 0 ≤ gCircle (x e) / 4 - elevU R * x e + p e * (gCircle (x e) - elevU R / R)) := by
  have hpi_gt : 3.14159 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < 3.1416 := by linarith [Real.pi_lt_d4]
  have hrt3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbTr_pos : 0 < bTr := by unfold bTr; linarith
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hRt_pos : 0 < R + bTr := by linarith
  set v := elevU R
  set k := v / R
  have hs_eq : 1 / 2 + bTr * (1 - Real.sqrt 3 / 2) = 3 * Real.sqrt 3 / 8 := by
    unfold bTr; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  constructor
  · intro v0 t ht hanti htrine
    by_cases hle : t ≤ bTr / R
    · have h1 : v0 ≤ (1 / 2 + t * R) / (1 + t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have h2 : (1 / 2 + t * R) / (1 + t) ≤ elevU R := by
        unfold elevU elevMap
        rw [div_le_div_iff₀ (by linarith) hRt_pos]
        have htr : t * R ≤ bTr := (le_div_iff₀ hR_pos).mp hle
        nlinarith
      exact le_trans h1 h2
    · push Not at hle
      have h1 : v0 ≤ (3 * Real.sqrt 3 / 8 + t * R * (Real.sqrt 3 / 2)) / (1 + t) :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      have h2 : (3 * Real.sqrt 3 / 8 + t * R * (Real.sqrt 3 / 2)) / (1 + t) ≤ elevU R := by
        unfold elevU elevMap
        rw [div_le_div_iff₀ (by linarith) hRt_pos]
        have htr : bTr < t * R := (div_lt_iff₀ hR_pos).mp hle
        have hdiff : (1 / 2 + bTr) * (R * (1 + t)) -
            (3 * Real.sqrt 3 / 8 + t * R * (Real.sqrt 3 / 2)) * (R + bTr) =
            (t * R - bTr) * ((1 / 2 + bTr) - (R + bTr) * (Real.sqrt 3 / 2)) +
              ((1 / 2 + bTr) - (3 * Real.sqrt 3 / 8 + bTr * (Real.sqrt 3 / 2))) * (R + bTr) := by
          ring
        have h2nd : (1 / 2 + bTr) - (3 * Real.sqrt 3 / 8 + bTr * (Real.sqrt 3 / 2)) = 0 := by
          linarith [hs_eq]
        have h1st : 0 ≤ (1 / 2 + bTr) - (R + bTr) * (Real.sqrt 3 / 2) := by
          nlinarith [hs_eq, hR2]
        nlinarith [hdiff, h2nd, h1st, htr]
      exact le_trans h1 h2
  · intro x hx hsumx
    have hvk : v + bTr * k = 1 / 2 + bTr := by
      dsimp only [k, v]; unfold elevU elevMap; field_simp [hR_ne, ne_of_gt hRt_pos]
    have hk_eq : k = (1 / 2 + bTr) / (R + bTr) := by
      dsimp only [k, v]; unfold elevU elevMap; field_simp [hR_ne]
    have hv_lt : v < 3 * (Real.sqrt 3 / 2) / 4 := by
      dsimp only [v]; unfold elevU elevMap; rw [div_lt_iff₀ hRt_pos]; unfold bTr; nlinarith
    set s := Real.sqrt 3 / 2
    set c0 := 1 / 4 + bTr / 3
    have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith
    have hk_lo : 0.889 < k := by rw [hk_eq, lt_div_iff₀ hRt_pos]; unfold bTr; nlinarith
    have hks_pos : 0 < k - s := by dsimp only [s]; linarith
    set D := (c0 * (Real.pi / 2) - v) / (k - s)
    have hD_ratio : 6.7 * c0 < D := by
      dsimp only [D]
      rw [lt_div_iff₀ hks_pos]
      have hpi_step : c0 * (3.14159 / 2) * (R + bTr) < c0 * (Real.pi / 2) * (R + bTr) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hc0_pos) hRt_pos
      have hlin : 6.7 * c0 * ((1 / 2 + bTr) - s * (R + bTr)) <
          c0 * (3.14159 / 2) * (R + bTr) - R * (1 / 2 + bTr) := by
        have hbT_lo : (1.116025 : ℝ) < bTr := by unfold bTr; linarith
        have hbT_hi : bTr < (1.11603 : ℝ) := by unfold bTr; linarith
        have hc0_lo : (0.622008 : ℝ) < c0 := by dsimp only [c0]; linarith
        have hc0_hi : c0 < (0.62201 : ℝ) := by dsimp only [c0]; linarith
        have hs_lo : (0.866025 : ℝ) < s := by dsimp only [s]; linarith
        have hs_hi : s < (0.86603 : ℝ) := by dsimp only [s]; linarith
        have h1 : 6.7 * c0 * ((1 / 2 + bTr) - s * (R + bTr)) ≤
            6.7 * 0.62201 * ((1 / 2 + 1.11603) - 0.866025 * (R + 1.116025)) := by
          have ha : (1 / 2 + bTr) - s * (R + bTr) ≤ (1 / 2 + 1.11603) - 0.866025 * (R + 1.116025) := by
            nlinarith only [hbT_lo, hbT_hi, hs_lo, hR1, hR2]
          have hb_nn : 0 ≤ (1 / 2 + bTr) - s * (R + bTr) := by
            nlinarith only [hbT_lo, hbT_hi, hs_hi, hR1, hR2]
          nlinarith only [ha, hb_nn, hc0_pos, hc0_hi]
        have h2 : 0.622008 * (3.14159 / 2) * (R + 1.116025) - R * (1 / 2 + 1.11603) ≤
            c0 * (3.14159 / 2) * (R + bTr) - R * (1 / 2 + bTr) := by
          nlinarith only [hc0_lo, hbT_lo, hbT_hi, hR1, hR2]
        nlinarith only [h1, h2, hR1, hR2]
      have hk_mul : (k - s) * (R + bTr) = (1 / 2 + bTr) - s * (R + bTr) := by
        rw [hk_eq]; field_simp [ne_of_gt hRt_pos]
      have hv_mul : (c0 * (Real.pi / 2) - v) * (R + bTr) =
          c0 * (Real.pi / 2) * (R + bTr) - R * (1 / 2 + bTr) := by
        dsimp only [v]; unfold elevU elevMap; field_simp [ne_of_gt hRt_pos]
      have hmul_gt : (6.7 * c0 * (k - s)) * (R + bTr) < (c0 * (Real.pi / 2) - v) * (R + bTr) := by
        have h1 : (6.7 * c0 * (k - s)) * (R + bTr) = 6.7 * c0 * ((k - s) * (R + bTr)) := by ring
        rw [h1, hk_mul, hv_mul]
        linarith only [hlin, hpi_step]
      exact lt_of_mul_lt_mul_right hmul_gt (le_of_lt hRt_pos)
    have hpoly_id : ∀ t : ℝ,
        gCircle t / 4 - v * t + (bTr / 3 + D * (t - 1 / 3)) * (gCircle t - k) =
          (c0 + D * (t - 1 / 3)) * (gCircle t - s) - c0 * (Real.pi / 2) * (t - 1 / 3) := by
      intro t
      have h1 : (1 / 4 + bTr / 3) * s - v / 3 - bTr * k / 3 = 0 := by
        dsimp only [s] at hs_eq ⊢; linarith only [hs_eq, hvk]
      have h2 : D * (k - s) = c0 * (Real.pi / 2) - v := div_mul_cancel₀ _ (ne_of_gt hks_pos)
      dsimp only [c0] at h2 ⊢
      linear_combination (1 / 3 - t) * h2 + h1
    have hH1_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        0 ≤ gCircle t / 4 - v * t + (bTr / 3 + D * (t - 1 / 3)) * (gCircle t - k) := by
      intro t ht0 ht1
      rw [hpoly_id t]
      set z := t - 1 / 3
      by_cases hcD : c0 + D * z ≤ 0
      · have hD_pos : 0 < D := by linarith only [hD_ratio, hc0_pos]
        have hz_neg : z < 0 := by nlinarith only [hD_pos, hc0_pos, hcD]
        have ht_lt : t < 1 / 3 := by dsimp only [z] at hz_neg; linarith only [hz_neg]
        have hgs : gCircle t ≤ s := by
          unfold gCircle; dsimp only [s]; rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by nlinarith only [ht0, Real.pi_pos])
            (by nlinarith only [Real.pi_pos])
            (by nlinarith only [ht_lt, Real.pi_pos])
        have h1 : 0 ≤ (c0 + D * z) * (gCircle t - s) :=
          mul_nonneg_of_nonpos_of_nonpos hcD (by linarith only [hgs])
        have h2 : 0 ≤ -(c0 * (Real.pi / 2) * z) := by
          have hcpi : 0 < c0 * (Real.pi / 2) := mul_pos hc0_pos (by positivity)
          nlinarith only [hcpi, hz_neg]
        linarith only [h1, h2]
      · push Not at hcD
        have htay := t10_sin_taylor_lb t
        have hstep : (c0 + D * z) * (gCircle t - s) - c0 * (Real.pi / 2) * z ≥
            (Real.pi / 2) * z ^ 2 * (D * (1 - Real.pi * z) - c0 * Real.pi) := by
          have h1 := mul_le_mul_of_nonneg_left htay (le_of_lt hcD)
          have h2 : (c0 + D * z) * ((Real.pi / 2) * z * (1 - Real.pi * z)) - c0 * (Real.pi / 2) * z =
              (Real.pi / 2) * z ^ 2 * (D * (1 - Real.pi * z) - c0 * Real.pi) := by ring
          have hz_eq : t - 1 / 3 = z := rfl
          have hs_eq' : Real.sqrt 3 / 2 = s := rfl
          rw [hz_eq, hs_eq'] at h1
          linarith only [h1, h2]
        have hbrack : 0 ≤ D * (1 - Real.pi * z) - c0 * Real.pi := by
          have hz_le : z ≤ 1 / 6 := by dsimp only [z]; linarith only [ht1]
          have h1mpz : 1 - Real.pi / 6 ≤ 1 - Real.pi * z := by nlinarith only [hz_le, Real.pi_pos]
          nlinarith only [hD_ratio, hpi_lt, hc0_pos, h1mpz]
        have hterm : 0 ≤ (Real.pi / 2) * z ^ 2 * (D * (1 - Real.pi * z) - c0 * Real.pi) :=
          mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) hbrack
        linarith only [hstep, hterm]
    have hH2_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → 0 ≤ gCircle t / 4 - v * t := by
      intro t ht0 ht1
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
      have h13_Icc : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
      have ha0 : 0 ≤ 1 - 3 * t := by linarith only [ht1]
      have hb0 : 0 ≤ 3 * t := by linarith only [ht0]
      have hconc := t10_gCircle_concave.2 h0_Icc h13_Icc ha0 hb0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconc
      have hg0 : gCircle 0 = 0 := by unfold gCircle; simp
      have hg13 : gCircle (1 / 3) = Real.sqrt 3 / 2 := by
        unfold gCircle; rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
      rw [show 3 * t * (1 / 3) = t by ring, hg0, hg13, mul_zero, zero_add] at hconc
      dsimp only [s] at hv_lt
      nlinarith only [hconc, hv_lt, ht0]
    have hmaster : ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bTr ∧
        ∀ e, 0 ≤ (1 / 4) * gCircle (x e) - v * x e + p e * (gCircle (x e) - k) := by
      apply t10_edge_alloc_master (1 / 4) v k bTr x (fun e => gCircle (x e)) hbTr_pos hsumx
        (fun e => bTr / 3 + D * (x e - 1 / 3))
      · rw [Fin.sum_univ_three] at hsumx ⊢
        have h : bTr / 3 + D * (x 0 - 1 / 3) + (bTr / 3 + D * (x 1 - 1 / 3)) +
            (bTr / 3 + D * (x 2 - 1 / 3)) = bTr + D * (x 0 + x 1 + x 2 - 1) := by ring
        rw [h, hsumx]; ring
      · intro e; have := hH1_all (x e) (hx e).1 (hx e).2; linarith only [this]
      · intro e hneg
        have hD_pos : 0 < D := by linarith only [hD_ratio, hc0_pos]
        have hlt13 : x e ≤ 1 / 3 := by nlinarith only [hneg, hD_pos, hbTr_pos]
        have := hH2_all (x e) (hx e).1 hlt13; linarith only [this]
      · intro e hgt
        by_contra hle; push Not at hle
        have hgs : gCircle (x e) ≤ s := by
          unfold gCircle; dsimp only [s]; rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by nlinarith only [(hx e).1, Real.pi_pos])
            (by nlinarith only [Real.pi_pos])
            (by nlinarith only [hle, Real.pi_pos])
        linarith only [hgt, hgs, hks_pos]
      · intro e hgt
        have hcont : ContinuousOn gCircle (Set.Icc (1 / 3) (x e)) := by
          unfold gCircle
          exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        have h13_le : 1 / 3 ≤ x e := by
          by_contra hlt; push Not at hlt
          have hgs : gCircle (x e) ≤ s := by
            unfold gCircle; dsimp only [s]; rw [← Real.sin_pi_div_three]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by nlinarith only [(hx e).1, Real.pi_pos])
              (by nlinarith only [Real.pi_pos])
              (by nlinarith only [hlt, Real.pi_pos])
          linarith only [hgt, hgs, hks_pos]
        have hg13 : gCircle (1 / 3) = s := by
          unfold gCircle; dsimp only [s]
          rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
        rcases intermediate_value_Icc h13_le hcont ⟨by rw [hg13]; linarith only [hks_pos], le_of_lt hgt⟩ with
          ⟨xk, hxk_mem, hxk_eq⟩
        have hxk_ge : 0 ≤ (1 / 4 + bTr / 2) * gCircle xk - v * xk - bTr * k / 2 := by
          have h1 := hH1_all xk (by linarith only [hxk_mem.1]) (le_trans hxk_mem.2 (hx e).2)
          rw [hxk_eq] at h1 ⊢; linarith only [h1]
        have hg12 : gCircle (1 / 2) = 1 := by
          unfold gCircle; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        have hhalf_eq : (1 / 4 + bTr / 2) * gCircle (1 / 2) - v * (1 / 2) - bTr * k / 2 = 0 := by
          rw [hg12]; linarith only [hvk]
        have hxk_lt : xk < 1 / 2 := by
          by_contra hge; push Not at hge
          have hxk12 : xk = 1 / 2 := le_antisymm (le_trans hxk_mem.2 (hx e).2) hge
          rw [hxk12, hg12] at hxk_eq
          have hk_lt1 : k < 1 := by rw [hk_eq, div_lt_one hRt_pos]; linarith only [hR1]
          linarith only [hxk_eq, hk_lt1]
        set tlam := (1 / 2 - x e) / (1 / 2 - xk)
        have htl0 : 0 ≤ tlam := div_nonneg (by linarith only [(hx e).2]) (by linarith only [hxk_lt])
        have htl1 : tlam ≤ 1 := (div_le_one (by linarith only [hxk_lt])).mpr (by linarith only [hxk_mem.2])
        have hconv_x : tlam * xk + (1 - tlam) * (1 / 2) = x e := by
          have hne : (1 / 2 : ℝ) - xk ≠ 0 := by linarith only [hxk_lt]
          have htm : tlam * (1 / 2 - xk) = 1 / 2 - x e := div_mul_cancel₀ _ hne
          linear_combination -htm
        have hxk_Icc : xk ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith only [hxk_mem.1], le_of_lt hxk_lt⟩
        have h12_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
        have hconc := t10_gCircle_concave.2 hxk_Icc h12_Icc htl0 (sub_nonneg.mpr htl1) (by ring)
        simp only [smul_eq_mul] at hconc; rw [hconv_x] at hconc
        have h1 := mul_le_mul_of_nonneg_left hconc (by linarith only [hbTr_pos] : (0 : ℝ) ≤ 1 / 4 + bTr / 2)
        have hcomb : 0 ≤ tlam * ((1 / 4 + bTr / 2) * gCircle xk - v * xk - bTr * k / 2) +
            (1 - tlam) * ((1 / 4 + bTr / 2) * gCircle (1 / 2) - v * (1 / 2) - bTr * k / 2) :=
          add_nonneg (mul_nonneg htl0 hxk_ge) (mul_nonneg (sub_nonneg.mpr htl1) (le_of_eq hhalf_eq.symm))
        have heq : 1 / 4 * gCircle (x e) - v * x e + bTr / 2 * (gCircle (x e) - k) =
            ((1 / 4 + bTr / 2) * gCircle (x e) -
              (1 / 4 + bTr / 2) * (tlam * gCircle xk + (1 - tlam) * gCircle (1 / 2))) +
            (tlam * ((1 / 4 + bTr / 2) * gCircle xk - v * xk - bTr * k / 2) +
              (1 - tlam) * ((1 / 4 + bTr / 2) * gCircle (1 / 2) - v * (1 / 2) - bTr * k / 2)) +
            v * (tlam * xk + (1 - tlam) * (1 / 2) - x e) := by ring
        rw [heq, sub_eq_zero.mpr hconv_x, mul_zero, add_zero]
        linarith only [h1, hcomb]
    rcases hmaster with ⟨p, hp0, hpsum, hpf⟩
    exact ⟨p, hp0, hpsum, fun e => by linarith only [hpf e]⟩

private lemma t10_gRed_le_s (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    gRed t ≤ Real.sqrt (2 / 3) := by
  unfold gRed
  apply Real.sqrt_le_sqrt
  have hcos_ge : 1 / 2 ≤ Real.cos (Real.pi * t) := by
    rw [← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos
      ⟨by nlinarith only [ht0, Real.pi_pos], by nlinarith only [ht1, Real.pi_pos]⟩
      ⟨by nlinarith only [Real.pi_pos], by nlinarith only [Real.pi_pos]⟩
      (by nlinarith only [ht1, Real.pi_pos])
  rw [div_le_div_iff₀ (by linarith only [Real.cos_le_one (Real.pi * t)]) (by norm_num)]
  linarith only [hcos_ge]

private lemma t10_part2_D_H1 (R : ℝ) (hR1 : 55 / 100 ≤ R) (hR2 : R ≤ 70 / 100) :
    let v := elevF R
    let k := v / R
    let s := Real.sqrt (2 / 3)
    let c0 := 1 / 4 + bRed / 3
    let gp := Real.pi * Real.sqrt 2 / 3
    let D := (c0 * gp - v) / (k - s)
    0 < k - s ∧ (9 / 4 : ℝ) * c0 < D ∧ v < 3 * s / 4 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        0 ≤ gRed t / 4 - v * t + (bRed / 3 + D * (t - 1 / 3)) * (gRed t - k)) := by
  have hpi_gt : 3.14159 < Real.pi := by linarith only [Real.pi_gt_d6]
  have hrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt6_lo : (2.44948 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt6_hi : Real.sqrt 6 < (2.44949 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbRed_pos : 0 < bRed := by unfold bRed; linarith only [hrt6_lo]
  have hR_pos : 0 < R := by linarith only [hR1]
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hRt_pos : 0 < R + bRed := by linarith only [hR_pos, hbRed_pos]
  dsimp only
  set v := elevF R
  set k := v / R
  set s := Real.sqrt (2 / 3)
  have hs_val : s = Real.sqrt 6 / 3 := by
    dsimp only [s]
    have hrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : Real.sqrt (2 / 3) * Real.sqrt 9 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [hrt9] at h1
    linarith only [h1]
  have hs_eq : 1 / 2 + bRed * (1 - s) = 3 * s / 4 := by
    rw [hs_val]; unfold bRed; nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hvk : v + bRed * k = 1 / 2 + bRed := by
    dsimp only [k, v]; unfold elevF elevMap; field_simp [hR_ne, ne_of_gt hRt_pos]
  have hk_eq : k = (1 / 2 + bRed) / (R + bRed) := by
    dsimp only [k, v]; unfold elevF elevMap; field_simp [hR_ne]
  have hk_lo : 0.847 < k := by
    rw [hk_eq, lt_div_iff₀ hRt_pos]; unfold bRed; nlinarith only [hR2, hrt6_lo, hrt6_hi]
  have hv_lt : v < 3 * s / 4 := by
    rw [hs_val]; dsimp only [v]; unfold elevF elevMap
    rw [div_lt_iff₀ hRt_pos]; unfold bRed; nlinarith only [hR1, hR2, hrt6_lo, hrt6_hi]
  set c0 := 1 / 4 + bRed / 3
  have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith only [hbRed_pos]
  have hks_pos : 0 < k - s := by rw [hs_val]; linarith only [hk_lo, hrt6_hi]
  set gp := Real.pi * Real.sqrt 2 / 3
  set D := (c0 * gp - v) / (k - s)
  have hD_ratio : (9 / 4 : ℝ) * c0 < D := by
    dsimp only [D]
    rw [lt_div_iff₀ hks_pos]
    have hgp_lo : 1.48 < gp := by dsimp only [gp]; nlinarith only [hpi_gt, hrt2_lo]
    have hgp_step : c0 * 1.48 * (R + bRed) < c0 * gp * (R + bRed) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgp_lo hc0_pos) hRt_pos
    have hlin : (9 / 4 : ℝ) * c0 * ((1 / 2 + bRed) - s * (R + bRed)) <
        c0 * 1.48 * (R + bRed) - R * (1 / 2 + bRed) := by
      have hbR_lo : (0.61237 : ℝ) < bRed := by unfold bRed; linarith only [hrt6_lo]
      have hbR_hi : bRed < (0.612375 : ℝ) := by unfold bRed; linarith only [hrt6_hi]
      have hc0_lo : (0.45412 : ℝ) < c0 := by dsimp only [c0]; linarith only [hbR_lo]
      have hc0_hi : c0 < (0.454125 : ℝ) := by dsimp only [c0]; linarith only [hbR_hi]
      have hs_lo : (0.81649 : ℝ) < s := by rw [hs_val]; linarith only [hrt6_lo]
      have hs_hi : s < (0.81650 : ℝ) := by rw [hs_val]; linarith only [hrt6_hi]
      have h1 : (9 / 4 : ℝ) * c0 * ((1 / 2 + bRed) - s * (R + bRed)) ≤
          (9 / 4 : ℝ) * 0.454125 * ((1 / 2 + 0.612375) - 0.81649 * (R + 0.61237)) := by
        have ha : (1 / 2 + bRed) - s * (R + bRed) ≤ (1 / 2 + 0.612375) - 0.81649 * (R + 0.61237) := by
          nlinarith only [hbR_lo, hbR_hi, hs_lo, hR1, hR2]
        have hb_nn : 0 ≤ (1 / 2 + bRed) - s * (R + bRed) := by
          nlinarith only [hbR_lo, hbR_hi, hs_hi, hR1, hR2]
        nlinarith only [ha, hb_nn, hc0_pos, hc0_hi]
      have h2 : 0.45412 * 1.48 * (R + 0.61237) - R * (1 / 2 + 0.612375) ≤
          c0 * 1.48 * (R + bRed) - R * (1 / 2 + bRed) := by
        nlinarith only [hc0_lo, hbR_lo, hbR_hi, hR1, hR2]
      nlinarith only [h1, h2, hR1, hR2]
    have hk_mul : (k - s) * (R + bRed) = (1 / 2 + bRed) - s * (R + bRed) := by
      rw [hk_eq]; field_simp [ne_of_gt hRt_pos]
    have hv_mul : (c0 * gp - v) * (R + bRed) = c0 * gp * (R + bRed) - R * (1 / 2 + bRed) := by
      dsimp only [v]; unfold elevF elevMap; field_simp [ne_of_gt hRt_pos]
    have hmul_gt : ((9 / 4 : ℝ) * c0 * (k - s)) * (R + bRed) < (c0 * gp - v) * (R + bRed) := by
      have h1 : ((9 / 4 : ℝ) * c0 * (k - s)) * (R + bRed) = (9 / 4 : ℝ) * c0 * ((k - s) * (R + bRed)) := by ring
      rw [h1, hk_mul, hv_mul]
      linarith only [hlin, hgp_step]
    exact lt_of_mul_lt_mul_right hmul_gt (le_of_lt hRt_pos)
  have hpoly_id : ∀ t : ℝ,
      gRed t / 4 - v * t + (bRed / 3 + D * (t - 1 / 3)) * (gRed t - k) =
        (c0 + D * (t - 1 / 3)) * (gRed t - s) - c0 * gp * (t - 1 / 3) := by
    intro t
    have h1 : (1 / 4 + bRed / 3) * s - v / 3 - bRed * k / 3 = 0 := by linarith only [hs_eq, hvk]
    have h2 : D * (k - s) = c0 * gp - v := div_mul_cancel₀ _ (ne_of_gt hks_pos)
    dsimp only [c0] at h2 ⊢
    linear_combination (1 / 3 - t) * h2 + h1
  refine ⟨hks_pos, hD_ratio, hv_lt, ?_⟩
  intro t ht0 ht1
  rw [hpoly_id t]
  set z := t - 1 / 3
  by_cases hcD : c0 + D * z ≤ 0
  · have hD_pos : 0 < D := by linarith only [hD_ratio, hc0_pos]
    have hz_neg : z < 0 := by nlinarith only [hD_pos, hc0_pos, hcD]
    have ht_lt : t < 1 / 3 := by dsimp only [z] at hz_neg; linarith only [hz_neg]
    have hgs : gRed t ≤ s := t10_gRed_le_s t ht0 (le_of_lt ht_lt)
    have hgp_pos : 0 < gp := by dsimp only [gp]; positivity
    have h1 : 0 ≤ (c0 + D * z) * (gRed t - s) :=
      mul_nonneg_of_nonpos_of_nonpos hcD (by linarith only [hgs])
    have h2 : 0 ≤ -(c0 * gp * z) := by
      have hcg : 0 < c0 * gp := mul_pos hc0_pos hgp_pos
      nlinarith only [hcg, hz_neg]
    linarith only [h1, h2]
  · push Not at hcD
    have hexp_lb := t10_gRed_exp_lb t ht0 ht1
    have hstep1 : (c0 + D * z) * (gRed t - s) - c0 * gp * z ≥
        (c0 * gp / 4) * ((1 + (D / c0) * z) * (1 - Real.exp (-4 * z)) - 4 * z) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_lb (le_of_lt hcD)
      have h2 : (c0 + D * z) * (gp * (1 - Real.exp (-4 * z)) / 4) - c0 * gp * z =
          (c0 * gp / 4) * ((1 + (D / c0) * z) * (1 - Real.exp (-4 * z)) - 4 * z) := by
        field_simp [ne_of_gt hc0_pos]
      have hz_eq : t - 1 / 3 = z := rfl
      have hs_eq' : Real.sqrt (2 / 3) = s := rfl
      have hgp_eq : Real.pi * Real.sqrt 2 / 3 = gp := rfl
      rw [hz_eq, hs_eq', hgp_eq] at h1
      linarith only [h1, h2]
    have hcoth := t10_exp_coth_bounds z (by dsimp only [z]; linarith only [ht0]) (by dsimp only [z]; linarith only [ht1])
    have hmono_D : (1 + (9 / 4 : ℝ) * z) * (1 - Real.exp (-4 * z)) ≤
        (1 + (D / c0) * z) * (1 - Real.exp (-4 * z)) := by
      have hD_gt : 9 / 4 < D / c0 := (lt_div_iff₀ hc0_pos).mpr hD_ratio
      by_cases hz0 : 0 ≤ z
      · have h1me : 0 ≤ 1 - Real.exp (-4 * z) := by
          linarith only [Real.exp_le_one_iff.mpr (show -4 * z ≤ 0 by linarith only [hz0])]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hD_gt, hz0]) h1me
      · push Not at hz0
        have h1me : 1 - Real.exp (-4 * z) ≤ 0 := by
          linarith only [Real.one_le_exp (show 0 ≤ -4 * z by linarith only [hz0])]
        exact mul_le_mul_of_nonpos_right (by nlinarith only [hD_gt, hz0]) h1me
    have hgp_pos : 0 < gp := by dsimp only [gp]; positivity
    have hpos_pre : 0 ≤ c0 * gp / 4 := by positivity
    have hbrack : 0 ≤ (1 + (D / c0) * z) * (1 - Real.exp (-4 * z)) - 4 * z := by
      linarith only [hcoth, hmono_D]
    nlinarith only [hstep1, hpos_pre, hbrack]

private lemma t10_part2_F (R : ℝ) (hR1 : 55 / 100 ≤ R) (hR2 : R ≤ 70 / 100)
    (x : Fin 3 → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) (hsumx : (∑ e, x e) = 1) :
    ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bRed ∧
      ∀ e, 0 ≤ gRed (x e) / 4 - elevF R * x e + p e * (gRed (x e) - elevF R / R) := by
  have hrt6_lo : (2.44948 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbRed_pos : 0 < bRed := by unfold bRed; linarith only [hrt6_lo]
  have hR_pos : 0 < R := by linarith only [hR1]
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hRt_pos : 0 < R + bRed := by linarith only [hR_pos, hbRed_pos]
  set v := elevF R
  set k := v / R
  set s := Real.sqrt (2 / 3)
  set c0 := 1 / 4 + bRed / 3
  set gp := Real.pi * Real.sqrt 2 / 3
  set D := (c0 * gp - v) / (k - s)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith only [hbRed_pos]
  have hvk : v + bRed * k = 1 / 2 + bRed := by
    dsimp only [k, v]; unfold elevF elevMap; field_simp [hR_ne, ne_of_gt hRt_pos]
  have hk_eq : k = (1 / 2 + bRed) / (R + bRed) := by
    dsimp only [k, v]; unfold elevF elevMap; field_simp [hR_ne]
  rcases t10_part2_D_H1 R hR1 hR2 with ⟨hks_pos, hD_ratio, hv_lt, hH1_all⟩
  change 0 < k - s at hks_pos
  change (9 / 4 : ℝ) * c0 < D at hD_ratio
  change v < 3 * s / 4 at hv_lt
  change ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 0 ≤ gRed t / 4 - v * t + (bRed / 3 + D * (t - 1 / 3)) * (gRed t - k) at hH1_all
  have hH2_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → 0 ≤ gRed t / 4 - v * t := by
    intro t ht0 ht1
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have h13_Icc : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have ha0 : 0 ≤ 1 - 3 * t := by linarith only [ht1]
    have hb0 : 0 ≤ 3 * t := by linarith only [ht0]
    have hconc := t10_gRed_concave.2 h0_Icc h13_Icc ha0 hb0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconc
    have hg0 : gRed 0 = 0 := by unfold gRed; simp
    have hg13 : gRed (1 / 3) = s := by
      unfold gRed; dsimp only [s]
      rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
    rw [show 3 * t * (1 / 3) = t by ring, hg0, hg13, mul_zero, zero_add] at hconc
    nlinarith only [hconc, hv_lt, ht0]
  have hmaster : ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bRed ∧
      ∀ e, 0 ≤ (1 / 4) * gRed (x e) - v * x e + p e * (gRed (x e) - k) := by
    apply t10_edge_alloc_master (1 / 4) v k bRed x (fun e => gRed (x e)) hbRed_pos hsumx
      (fun e => bRed / 3 + D * (x e - 1 / 3))
    · rw [Fin.sum_univ_three] at hsumx ⊢
      have h : bRed / 3 + D * (x 0 - 1 / 3) + (bRed / 3 + D * (x 1 - 1 / 3)) +
          (bRed / 3 + D * (x 2 - 1 / 3)) = bRed + D * (x 0 + x 1 + x 2 - 1) := by ring
      rw [h, hsumx]; ring
    · intro e; have := hH1_all (x e) (hx e).1 (hx e).2; linarith only [this]
    · intro e hneg
      have hD_pos : 0 < D := by linarith only [hD_ratio, hc0_pos]
      have hlt13 : x e ≤ 1 / 3 := by nlinarith only [hneg, hD_pos, hbRed_pos]
      have := hH2_all (x e) (hx e).1 hlt13; linarith only [this]
    · intro e hgt
      by_contra hle; push Not at hle
      have hgs : gRed (x e) ≤ s := t10_gRed_le_s (x e) (hx e).1 hle
      linarith only [hgt, hgs, hks_pos]
    · intro e hgt
      have h13_le : 1 / 3 ≤ x e := by
        by_contra hlt; push Not at hlt
        have hgs : gRed (x e) ≤ s := t10_gRed_le_s (x e) (hx e).1 (le_of_lt hlt)
        linarith only [hgt, hgs, hks_pos]
      have hcont : ContinuousOn gRed (Set.Icc (1 / 3) (x e)) := by
        unfold gRed
        apply ContinuousOn.sqrt
        apply ContinuousOn.div
        · exact (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))).continuousOn
        · exact (continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).continuousOn
        · intro t _; linarith only [Real.cos_le_one (Real.pi * t)]
      have hg13 : gRed (1 / 3) = s := by
        unfold gRed; dsimp only [s]
        rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
      rcases intermediate_value_Icc h13_le hcont ⟨by rw [hg13]; linarith only [hks_pos], le_of_lt hgt⟩ with
        ⟨xk, hxk_mem, hxk_eq⟩
      have hxk_ge : 0 ≤ (1 / 4 + bRed / 2) * gRed xk - v * xk - bRed * k / 2 := by
        have h1 := hH1_all xk (by linarith only [hxk_mem.1]) (le_trans hxk_mem.2 (hx e).2)
        rw [hxk_eq] at h1 ⊢; linarith only [h1]
      have hg12 : gRed (1 / 2) = 1 := by
        unfold gRed; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
        norm_num
      have hhalf_eq : (1 / 4 + bRed / 2) * gRed (1 / 2) - v * (1 / 2) - bRed * k / 2 = 0 := by
        rw [hg12]; linarith only [hvk]
      have hxk_lt : xk < 1 / 2 := by
        by_contra hge; push Not at hge
        have hxk12 : xk = 1 / 2 := le_antisymm (le_trans hxk_mem.2 (hx e).2) hge
        rw [hxk12, hg12] at hxk_eq
        have hk_lt1 : k < 1 := by rw [hk_eq, div_lt_one hRt_pos]; linarith only [hR1]
        linarith only [hxk_eq, hk_lt1]
      set tlam := (1 / 2 - x e) / (1 / 2 - xk)
      have htl0 : 0 ≤ tlam := div_nonneg (by linarith only [(hx e).2]) (by linarith only [hxk_lt])
      have htl1 : tlam ≤ 1 := (div_le_one (by linarith only [hxk_lt])).mpr (by linarith only [hxk_mem.2])
      have hconv_x : tlam * xk + (1 - tlam) * (1 / 2) = x e := by
        have hne : (1 / 2 : ℝ) - xk ≠ 0 := by linarith only [hxk_lt]
        have htm : tlam * (1 / 2 - xk) = 1 / 2 - x e := div_mul_cancel₀ _ hne
        linear_combination -htm
      have hxk_Icc : xk ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith only [hxk_mem.1], le_of_lt hxk_lt⟩
      have h12_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
      have hconc := t10_gRed_concave.2 hxk_Icc h12_Icc htl0 (sub_nonneg.mpr htl1) (by ring)
      simp only [smul_eq_mul] at hconc; rw [hconv_x] at hconc
      have h1 := mul_le_mul_of_nonneg_left hconc (by linarith only [hbRed_pos] : (0 : ℝ) ≤ 1 / 4 + bRed / 2)
      have hcomb : 0 ≤ tlam * ((1 / 4 + bRed / 2) * gRed xk - v * xk - bRed * k / 2) +
          (1 - tlam) * ((1 / 4 + bRed / 2) * gRed (1 / 2) - v * (1 / 2) - bRed * k / 2) :=
        add_nonneg (mul_nonneg htl0 hxk_ge) (mul_nonneg (sub_nonneg.mpr htl1) (le_of_eq hhalf_eq.symm))
      have heq : 1 / 4 * gRed (x e) - v * x e + bRed / 2 * (gRed (x e) - k) =
          ((1 / 4 + bRed / 2) * gRed (x e) -
            (1 / 4 + bRed / 2) * (tlam * gRed xk + (1 - tlam) * gRed (1 / 2))) +
          (tlam * ((1 / 4 + bRed / 2) * gRed xk - v * xk - bRed * k / 2) +
            (1 - tlam) * ((1 / 4 + bRed / 2) * gRed (1 / 2) - v * (1 / 2) - bRed * k / 2)) +
          v * (tlam * xk + (1 - tlam) * (1 / 2) - x e) := by ring
      rw [heq, sub_eq_zero.mpr hconv_x, mul_zero, add_zero]
      linarith only [h1, hcomb]
  rcases hmaster with ⟨p, hp0, hpsum, hpf⟩
  exact ⟨p, hp0, hpsum, fun e => by linarith only [hpf e]⟩

theorem t10_qubit_sharp_planar_certificates :
    (∀ R : ℝ, 55 / 100 ≤ R → R ≤ 70 / 100 →
      (∀ v t : ℝ, 0 ≤ t →
        (1 + t) * v ≤ 1 / 2 + t * R →
        (1 + t) * v ≤ 3 * Real.sqrt 3 / 8 + t * R * (Real.sqrt 3 / 2) →
        v ≤ elevU R) ∧
      (∀ x : Fin 3 → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) → (∑ e, x e) = 1 →
        ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bTr ∧
          ∀ e, 0 ≤ gCircle (x e) / 4 - elevU R * x e + p e * (gCircle (x e) - elevU R / R))) ∧
    (∀ R : ℝ, 55 / 100 ≤ R → R ≤ 70 / 100 →
      ∀ x : Fin 3 → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) → (∑ e, x e) = 1 →
        ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bRed ∧
          ∀ e, 0 ≤ gRed (x e) / 4 - elevF R * x e + p e * (gRed (x e) - elevF R / R)) :=
  ⟨t10_part1_U, t10_part2_F⟩

end WernerSteeringBell
