-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T11 — Inscribed-Ball Tetrahedral Geometry, South-Cap Integral, and Three-Band Edge Allocation
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

private lemma t11_gCircle_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) gCircle := by
  have hderiv1 : ∀ x, HasDerivAt gCircle (Real.pi * Real.cos (Real.pi * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact ((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).congr_deriv (by ring)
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

private lemma t11_sin_taylor_lb (x : ℝ) :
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
    exact (((h1.add h2).sub h3).add h4).congr_deriv (by dsimp only [φ']; ring)
  have hderiv2 : ∀ t, HasDerivAt φ' (1 - Real.sin (t + Real.pi / 3)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).const_mul (-(Real.sqrt 3 / 2))
    have h2 := (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
    refine (((h1.add h2).sub_const (1 / 2 : ℝ)).add (hasDerivAt_id t)).congr_deriv ?_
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

private lemma t11_geom_aopp (h aOpp : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 3)
    (ha1 : h < aOpp) (ha2 : aOpp ≤ 1)
    (hball : (aOpp - h) * (1 - h ^ 2) - 2 * h * Real.sqrt (1 - aOpp ^ 2) * Real.sqrt (1 - h ^ 2) ≥
      h ^ 2 * (aOpp + h)) :
    3 * h - 4 * h ^ 3 ≤ aOpp := by
  set θ := Real.arcsin h
  set γ := Real.arcsin aOpp
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hh0
  have hθ_le : θ ≤ Real.pi / 6 := by
    rw [← Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
      (by nlinarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2)]
    apply Real.arcsin_le_arcsin
    rw [Real.sin_pi_div_six]; linarith
  have hγ_le : γ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two aOpp
  have hγ_gt : θ < γ := Real.arcsin_lt_arcsin (by linarith) ha1 ha2
  have hsinθ : Real.sin θ = h := Real.sin_arcsin (by linarith) (by linarith)
  have hcosθ : Real.cos θ = Real.sqrt (1 - h ^ 2) := Real.cos_arcsin h
  have hsinγ : Real.sin γ = aOpp := Real.sin_arcsin (by linarith) ha2
  have hcosγ : Real.cos γ = Real.sqrt (1 - aOpp ^ 2) := Real.cos_arcsin aOpp
  have hsin_sub : Real.sin (γ - 2 * θ) ≥ Real.sin θ := by
    rw [Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul, hsinγ, hcosγ, hsinθ, hcosθ]
    have hsc : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
    have hcos2 : 2 * Real.sqrt (1 - h ^ 2) ^ 2 - 1 = 1 - 2 * h ^ 2 := by rw [hsc]; ring
    rw [hcos2]; linarith
  have hγ_ge : 3 * θ ≤ γ := by
    by_contra hlt; push Not at hlt
    have hsin_lt : Real.sin (γ - 2 * θ) < Real.sin θ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith
  have hsin3 : Real.sin (3 * θ) = 3 * h - 4 * h ^ 3 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hsinθ]
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hsinθ] at hsq; nlinarith
  rw [← hsin3, ← hsinγ]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hγ_le hγ_ge

private lemma t11_geom_D (h aOpp D : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 3)
    (ha1 : 3 * h - 4 * h ^ 3 ≤ aOpp) (ha2 : aOpp ≤ 1) (hD0 : 0 < D)
    (hquad : (aOpp - h) * D ^ 2 + 2 * h * Real.sqrt (1 - aOpp ^ 2) * D ≥ h ^ 2 * (aOpp + h)) :
    2 * h ^ 2 / (1 - 2 * h ^ 2) ≤ D / Real.sqrt (1 - h ^ 2) := by
  have ha_gt : h < aOpp := by nlinarith
  have h1mh2_pos : 0 < 1 - h ^ 2 := by nlinarith
  have hrt_h_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr h1mh2_pos
  have hrt_a_nn : 0 ≤ Real.sqrt (1 - aOpp ^ 2) := Real.sqrt_nonneg _
  have hsum_rt_pos : 0 < Real.sqrt (1 - h ^ 2) + Real.sqrt (1 - aOpp ^ 2) := by linarith
  set Dstar := h * (aOpp + h) / (Real.sqrt (1 - h ^ 2) + Real.sqrt (1 - aOpp ^ 2))
  have hroot : (aOpp - h) * Dstar ^ 2 + 2 * h * Real.sqrt (1 - aOpp ^ 2) * Dstar =
      h ^ 2 * (aOpp + h) := by
    dsimp only [Dstar]
    have hne := ne_of_gt hsum_rt_pos
    have hsq_h : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (le_of_lt h1mh2_pos)
    have hsq_a : Real.sqrt (1 - aOpp ^ 2) ^ 2 = 1 - aOpp ^ 2 := Real.sq_sqrt (by nlinarith)
    field_simp [hne]
    nlinarith [hsq_h, hsq_a]
  have hD_ge : Dstar ≤ D := by
    by_contra hlt; push Not at hlt
    have h1 : (aOpp - h) * D ^ 2 < (aOpp - h) * Dstar ^ 2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (le_of_lt hD0) (by norm_num)) (by linarith)
    have h2 : 2 * h * Real.sqrt (1 - aOpp ^ 2) * D ≤ 2 * h * Real.sqrt (1 - aOpp ^ 2) * Dstar :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
    linarith
  set θ := Real.arcsin h
  set γ := Real.arcsin aOpp
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hh0
  have hθ_le : θ ≤ Real.pi / 6 := by
    rw [← Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
      (by nlinarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2)]
    apply Real.arcsin_le_arcsin
    rw [Real.sin_pi_div_six]; linarith
  have hγ_le : γ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two aOpp
  have hsinθ : Real.sin θ = h := Real.sin_arcsin (by linarith) (by linarith)
  have hcosθ : Real.cos θ = Real.sqrt (1 - h ^ 2) := Real.cos_arcsin h
  have hsinγ : Real.sin γ = aOpp := Real.sin_arcsin (by linarith) ha2
  have hcosγ : Real.cos γ = Real.sqrt (1 - aOpp ^ 2) := Real.cos_arcsin aOpp
  have hsin3 : Real.sin (3 * θ) = 3 * h - 4 * h ^ 3 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hsinθ]
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hsinθ] at hsq; nlinarith
  have hγ_ge : 3 * θ ≤ γ := by
    by_contra hlt; push Not at hlt
    have hsin_lt : Real.sin γ < Real.sin (3 * θ) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.arcsin_pos.mpr (by linarith : 0 < aOpp)])
        (by linarith) hlt
    linarith
  have hsin_diff : Real.sin θ ≤ Real.sin (γ - 2 * θ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcross : (aOpp + h) * (1 - 2 * h ^ 2) ≥
      2 * h * Real.sqrt (1 - h ^ 2) * (Real.sqrt (1 - h ^ 2) + Real.sqrt (1 - aOpp ^ 2)) := by
    have hcos2θ : Real.cos (2 * θ) = 1 - 2 * h ^ 2 := by
      rw [Real.cos_two_mul, hcosθ, Real.sq_sqrt (le_of_lt h1mh2_pos)]; ring
    have hsin2θ : Real.sin (2 * θ) = 2 * h * Real.sqrt (1 - h ^ 2) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ]
    have h1 : Real.sin (γ - 2 * θ) = Real.sin γ * Real.cos (2 * θ) - Real.cos γ * Real.sin (2 * θ) :=
      Real.sin_sub γ (2 * θ)
    have h2 : Real.sin θ = Real.sin (2 * θ) * Real.cos θ - Real.cos (2 * θ) * Real.sin θ := by
      have := Real.sin_sub (2 * θ) θ
      rw [show 2 * θ - θ = θ by ring] at this
      exact this
    rw [hsinγ, hcosγ, hcos2θ, hsin2θ] at h1
    rw [hsinθ, hcosθ, hcos2θ, hsin2θ] at h2
    rw [hsinθ] at hsin_diff
    linarith only [h1, h2, hsin_diff]
  have hDstar_ge : 2 * h ^ 2 * Real.sqrt (1 - h ^ 2) / (1 - 2 * h ^ 2) ≤ Dstar := by
    dsimp only [Dstar]
    rw [div_le_div_iff₀ (by nlinarith) hsum_rt_pos]
    nlinarith only [hh0, hcross]
  rw [div_le_div_iff₀ (by nlinarith) hrt_h_pos]
  have hfinal := le_trans hDstar_ge hD_ge
  rw [div_le_iff₀ (by nlinarith)] at hfinal
  nlinarith only [hfinal]

private lemma t11_south_cap_integral (q : ℝ) (hq : 0 ≤ q) :
    (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(2 * q), Real.sqrt (2 * u)) = (4 / 3) * (q * Real.sqrt q) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    let F : ℝ → ℝ := fun u => (1 / 3 : ℝ) * (2 * u) * Real.sqrt (2 * u)
    have hcont : ContinuousOn F (Set.Icc 0 (2 * q)) := by
      dsimp only [F]
      exact ((continuous_const.mul (continuous_const.mul continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).continuousOn
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (2 * q), HasDerivAt F (Real.sqrt (2 * u)) u := by
      intro u hu
      have h2u_pos : 0 < 2 * u := by linarith [hu.1]
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hrt : HasDerivAt (fun t => Real.sqrt (2 * t)) (1 / Real.sqrt (2 * u)) u :=
        (hlin.sqrt (ne_of_gt h2u_pos)).congr_deriv (by ring)
      have hprod := (hlin.const_mul (1 / 3 : ℝ)).mul hrt
      refine hprod.congr_deriv ?_
      have hne : Real.sqrt (2 * u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2u_pos)
      field_simp [hne]
      rw [Real.sq_sqrt (le_of_lt h2u_pos)]; ring
    have hint : IntervalIntegrable (fun u => Real.sqrt (2 * u)) MeasureTheory.volume 0 (2 * q) :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * q)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint
    rw [heq]
    dsimp only [F]
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4q : Real.sqrt (2 * (2 * q)) = 2 * Real.sqrt q := by
      rw [show 2 * (2 * q) = 4 * q by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hrt4]
    rw [h4q]; norm_num; ring

private lemma t11_scale_all_le (A v k b : ℝ) (x l p_raw : Fin 3 → ℝ)
    (hb : 0 < b) (hp_sum : (∑ e : Fin 3, p_raw e) = b)
    (hle_all : ∀ e, l e ≤ k)
    (hH1 : ∀ e, 0 ≤ A * l e - v * x e + p_raw e * (l e - k))
    (hH2 : ∀ e, p_raw e < 0 → 0 ≤ A * l e - v * x e) :
    ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = b ∧
      ∀ e, 0 ≤ A * l e - v * x e + p e * (l e - k) := by
  let p_pos : Fin 3 → ℝ := fun e => max 0 (p_raw e)
  have hsum_pos : b ≤ ∑ e : Fin 3, p_pos e := by
    calc b = ∑ e : Fin 3, p_raw e := hp_sum.symm
      _ ≤ ∑ e : Fin 3, p_pos e := Finset.sum_le_sum (fun e _ => le_max_right _ _)
  have hsum_gt : 0 < ∑ e : Fin 3, p_pos e := lt_of_lt_of_le hb hsum_pos
  let sc : ℝ := b / ∑ e : Fin 3, p_pos e
  have hsc0 : 0 ≤ sc := div_nonneg (le_of_lt hb) (le_of_lt hsum_gt)
  have hsc1 : sc ≤ 1 := (div_le_one hsum_gt).mpr hsum_pos
  refine ⟨fun e => sc * p_pos e, fun e => mul_nonneg hsc0 (le_max_left _ _), ?_, ?_⟩
  · rw [← Finset.mul_sum]; exact div_mul_cancel₀ b (ne_of_gt hsum_gt)
  · intro e
    have hfeas : 0 ≤ A * l e - v * x e + p_pos e * (l e - k) := by
      dsimp only [p_pos]
      by_cases hn : p_raw e < 0
      · rw [max_eq_left (le_of_lt hn), zero_mul, add_zero]; exact hH2 e hn
      · push Not at hn; rw [max_eq_right hn]; exact hH1 e
    have hle : sc * p_pos e ≤ p_pos e := mul_le_of_le_one_left (le_max_left _ _) hsc1
    have hmono : p_pos e * (l e - k) ≤ (sc * p_pos e) * (l e - k) :=
      mul_le_mul_of_nonpos_right hle (by linarith [hle_all e])
    linarith

private lemma t11_band_le_k_check (R v h : ℝ)
    (hRv : (R = R0_val ∧ v = R1_val) ∨ (R = R1_val ∧ v = R2_val))
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 3) :
    let k := v / R
    let rc := tetRcirc h
    let A := tetCapA h
    let vt := tetVtilde h v
    let s := rc * (Real.sqrt 3 / 2)
    let cf := A + bTet / 3
    let D1 := (cf * rc * (Real.pi / 2) - vt) / (k - s)
    0 < k - s ∧
    0 < D1 ∧
    3 * A * s ≥ vt ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → rc * gCircle t ≤ k →
      0 ≤ A * (rc * gCircle t) - vt * t + (bTet / 3 + D1 * (t - 1 / 3)) * (rc * gCircle t - k)) := by
  intro k rc A vt s cf D1
  have hpi_gt : 3.14159 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < 3.1416 := by linarith [Real.pi_lt_d4]
  have hrt3_lo : (0.86602 : ℝ) < Real.sqrt 3 / 2 := by
    have : (1.73204 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hrt3_hi : Real.sqrt 3 / 2 < (0.86603 : ℝ) := by
    have : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hvk_sum : v + bTet * k = 1.35 := by
    rcases hRv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [k]; unfold R0_val R1_val bTet; norm_num
    · dsimp only [k]; unfold R1_val R2_val bTet; norm_num
  have hstep_bounds :
      (0.60428 < v ∧ v < 0.60430 ∧ 0.87730 < k ∧ k < 0.87731) ∨
      (0.56095 < v ∧ v < 0.56096 ∧ 0.92828 < k ∧ k < 0.92829) := by
    rcases hRv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; dsimp only [k]; unfold R0_val R1_val; norm_num
    · right; dsimp only [k]; unfold R1_val R2_val; norm_num
  have hv_lo : 0.56095 < v := by rcases hstep_bounds with h | h <;> linarith
  have hv_hi : v < 0.60430 := by rcases hstep_bounds with h | h <;> linarith
  have hk_lo : 0.87730 < k := by rcases hstep_bounds with h | h <;> linarith
  have hk_hi : k < 0.92829 := by rcases hstep_bounds with h | h <;> linarith
  have hrc_le1 : rc ≤ 1 := by
    dsimp only [rc]; unfold tetRcirc; rw [Real.sqrt_le_one]; nlinarith
  have hrc_lo : (0.94280 : ℝ) ≤ rc := by
    dsimp only [rc]; unfold tetRcirc; rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
  have hks_pos : 0 < k - s := by dsimp only [s]; nlinarith
  have hcf_pos : 0 < cf := by
    dsimp only [cf, A]; unfold tetCapA bTet; split_ifs <;> norm_num
  have hvt_eq : vt + bTet * k = 1.35 - tetCapQ h * (v + (1 - tetCapQ h) * h) := by
    dsimp only [vt]; unfold tetVtilde; linarith [hvk_sum]
  have hband : 0 ≤ 3 * cf * s - vt - bTet * k ∧ 5.2 * cf ≤ D1 ∧ vt ≤ 3 * A * s := by
    by_cases h1 : h ≤ 225 / 1000
    · have hq : tetCapQ h = 0 := by unfold tetCapQ; simp only [h1, ↓reduceIte]
      have hA : A = 250 / 1000 := by dsimp only [A]; unfold tetCapA; simp only [h1, ↓reduceIte]
      have hrc1 : (0.97435 : ℝ) ≤ rc := by
        dsimp only [rc]; unfold tetRcirc; rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
      have h3cf : 3 * cf = 1.60 := by dsimp only [cf]; rw [hA]; unfold bTet; norm_num
      have hmargin : (0.00008 : ℝ) < 3 * cf * s - vt - bTet * k := by
        have hvt1 : vt + bTet * k = 1.35 := by rw [hvt_eq, hq]; ring
        have h3s_gt : (1.35008 : ℝ) < 3 * cf * s := by
          rw [h3cf]; dsimp only [s, rc]; unfold tetRcirc
          have hrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hprod : 1.60 * (Real.sqrt (1 - h ^ 2) * (Real.sqrt 3 / 2)) =
              Real.sqrt (1.60 ^ 2 * ((1 - h ^ 2) * (3 / 4))) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_mul (by nlinarith), Real.sqrt_div (by norm_num), hrt4]
          rw [hprod, Real.lt_sqrt (by norm_num)]; nlinarith
        linarith
      have hD1 : 5.2 * cf ≤ D1 := by
        dsimp only [D1]; rw [le_div_iff₀ hks_pos]
        have hcf_val : cf = 1.60 / 3 := by linarith
        have hvt_v : vt = v := by dsimp only [vt]; unfold tetVtilde; rw [hq]; ring
        rw [hvt_v, hcf_val]; dsimp only [s]
        rcases hstep_bounds with ⟨_, hv1, _, hk1⟩ | ⟨_, hv2, _, hk2⟩
        · nlinarith only [hrc1, hrt3_lo, hrt3_hi, hpi_gt, hk1, hv1]
        · nlinarith only [hrc1, hrt3_lo, hrt3_hi, hpi_gt, hk2, hv2]
      have hAs : vt ≤ 3 * A * s := by
        have hvt_v : vt = v := by dsimp only [vt]; unfold tetVtilde; rw [hq]; ring
        rw [hvt_v, hA]; dsimp only [s]; nlinarith only [hrc1, hrt3_lo, hv_hi]
      exact ⟨le_of_lt (lt_trans (by norm_num) hmargin), hD1, hAs⟩
    · push Not at h1
      have h1n : ¬ h ≤ 225 / 1000 := not_le.mpr h1
      by_cases h2 : h ≤ 260 / 1000
      · have hq : tetCapQ h = 3 / 100 := by unfold tetCapQ; simp only [h1n, h2, ↓reduceIte]
        have hA : A = 247 / 1000 := by dsimp only [A]; unfold tetCapA; simp only [h1n, h2, ↓reduceIte]
        have hrc2 : (0.96560 : ℝ) ≤ rc := by
          dsimp only [rc]; unfold tetRcirc; rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
        have hcf_val : cf = 247 / 1000 + 17 / 60 := by dsimp only [cf]; rw [hA]; unfold bTet; norm_num
        have hvt_ub : vt + bTet * k ≤ 1.35 - (3 / 100) * (0.56095 + (97 / 100) * 0.225) := by
          rw [hvt_eq, hq]; nlinarith only [hv_lo, h1]
        have hmargin : 0 ≤ 3 * cf * s - vt - bTet * k := by
          rw [hcf_val]; dsimp only [s]; nlinarith only [hrc2, hrt3_lo, hvt_ub]
        have hD1 : 5.2 * cf ≤ D1 := by
          dsimp only [D1]; rw [le_div_iff₀ hks_pos, hcf_val]
          have hvt_le : vt ≤ (97 / 100) * (v - (3 / 100) * 0.225) := by
            dsimp only [vt]; unfold tetVtilde; rw [hq]; nlinarith only [h1]
          dsimp only [s]
          rcases hstep_bounds with ⟨_, hv1, _, hk1⟩ | ⟨_, hv2, _, hk2⟩
          · nlinarith only [hrc2, hrt3_lo, hrt3_hi, hpi_gt, hk1, hv1, hvt_le]
          · nlinarith only [hrc2, hrt3_lo, hrt3_hi, hpi_gt, hk2, hv2, hvt_le]
        have hAs : vt ≤ 3 * A * s := by
          have hvt_le : vt ≤ (97 / 100) * (0.60430 - (3 / 100) * 0.225) := by
            dsimp only [vt]; unfold tetVtilde; rw [hq]; nlinarith only [hv_hi, h1]
          rw [hA]; dsimp only [s]; nlinarith only [hrc2, hrt3_lo, hvt_le]
        exact ⟨hmargin, hD1, hAs⟩
      · push Not at h2
        have h2n : ¬ h ≤ 260 / 1000 := not_le.mpr h2
        have hq : tetCapQ h = 13 / 100 := by unfold tetCapQ; simp only [h1n, h2n, ↓reduceIte]
        have hA : A = 230 / 1000 := by dsimp only [A]; unfold tetCapA; simp only [h1n, h2n, ↓reduceIte]
        have hcf_val : cf = 230 / 1000 + 17 / 60 := by dsimp only [cf]; rw [hA]; unfold bTet; norm_num
        have hvt_ub : vt + bTet * k ≤ 1.35 - (13 / 100) * (0.56095 + (87 / 100) * 0.260) := by
          rw [hvt_eq, hq]; nlinarith only [hv_lo, h2]
        have hmargin : 0 ≤ 3 * cf * s - vt - bTet * k := by
          rw [hcf_val]; dsimp only [s]; nlinarith only [hrc_lo, hrt3_lo, hvt_ub]
        have hD1 : 5.2 * cf ≤ D1 := by
          dsimp only [D1]; rw [le_div_iff₀ hks_pos, hcf_val]
          have hvt_le : vt ≤ (87 / 100) * (v - (13 / 100) * 0.260) := by
            dsimp only [vt]; unfold tetVtilde; rw [hq]; nlinarith only [h2]
          dsimp only [s]
          rcases hstep_bounds with ⟨_, hv1, _, hk1⟩ | ⟨_, hv2, _, hk2⟩
          · nlinarith only [hrc_lo, hrt3_lo, hrt3_hi, hpi_gt, hk1, hv1, hvt_le]
          · nlinarith only [hrc_lo, hrt3_lo, hrt3_hi, hpi_gt, hk2, hv2, hvt_le]
        have hAs : vt ≤ 3 * A * s := by
          have hvt_le : vt ≤ (87 / 100) * (0.60430 - (13 / 100) * 0.260) := by
            dsimp only [vt]; unfold tetVtilde; rw [hq]; nlinarith only [hv_hi, h2]
          rw [hA]; dsimp only [s]; nlinarith only [hrc_lo, hrt3_lo, hvt_le]
        exact ⟨hmargin, hD1, hAs⟩
  refine ⟨hks_pos, by linarith only [hband.2.1, hcf_pos], hband.2.2, ?_⟩
  intro t ht0 ht1 hlk
  have hpoly_id : A * (rc * gCircle t) - vt * t + (bTet / 3 + D1 * (t - 1 / 3)) * (rc * gCircle t - k) =
      (3 * cf * s - vt - bTet * k) / 3 + (cf + D1 * (t - 1 / 3)) * (rc * gCircle t - s) -
        cf * rc * (Real.pi / 2) * (t - 1 / 3) := by
    have hD1_eq : D1 * (k - s) = cf * rc * (Real.pi / 2) - vt := div_mul_cancel₀ _ (ne_of_gt hks_pos)
    dsimp only [cf] at hD1_eq ⊢
    linear_combination (1 / 3 - t) * hD1_eq
  rw [hpoly_id]
  set z := t - 1 / 3
  by_cases hcD : cf + D1 * z ≤ 0
  · have hz_neg : z < 0 := by nlinarith only [hband.2.1, hcf_pos, hcD]
    have ht_lt : t < 1 / 3 := by dsimp only [z] at hz_neg; linarith
    have hgs : rc * gCircle t ≤ s := by
      dsimp only [s]; unfold gCircle
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hrc_lo])
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith only [ht0, Real.pi_pos])
        (by nlinarith only [Real.pi_pos])
        (by nlinarith only [ht_lt, Real.pi_pos])
    have h1 : 0 ≤ (cf + D1 * z) * (rc * gCircle t - s) :=
      mul_nonneg_of_nonpos_of_nonpos hcD (by linarith only [hgs])
    have h2 : 0 ≤ -(cf * rc * (Real.pi / 2) * z) := by
      have hrc_pos : 0 < rc := by linarith only [hrc_lo]
      have hcfr : 0 < cf * rc * (Real.pi / 2) := mul_pos (mul_pos hcf_pos hrc_pos) (by positivity)
      nlinarith only [hcfr, hz_neg]
    have hdiv3 : 0 ≤ (3 * cf * s - vt - bTet * k) / 3 := by linarith only [hband.1]
    have h2' : 0 ≤ -(cf * rc * (Real.pi / 2) * z) := h2
    linarith only [hdiv3, h1, h2']
  · push Not at hcD
    have ht_le45 : t ≤ 45 / 100 := by
      by_contra hgt45; push Not at hgt45
      have hsin_ge : Real.cos (Real.pi / 20) ≤ gCircle t := by
        unfold gCircle; rw [← Real.sin_pi_div_two_sub]
        rw [show Real.pi / 2 - Real.pi / 20 = Real.pi * (45 / 100) by ring]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith only [Real.pi_pos])
          (by nlinarith only [ht1, Real.pi_pos])
          (by nlinarith only [hgt45, Real.pi_pos])
      have hcos_lb : 1 - (Real.pi / 20) ^ 2 / 2 ≤ Real.cos (Real.pi / 20) :=
        Real.one_sub_sq_div_two_le_cos
      have hcos_gt : (0.987 : ℝ) < Real.cos (Real.pi / 20) := by nlinarith only [hcos_lb, hpi_lt, hpi_gt]
      nlinarith only [hrc_lo, hsin_ge, hcos_gt, hlk, hk_hi]
    have hz_le : z ≤ 7 / 60 := by dsimp only [z]; linarith only [ht_le45]
    have htay := t11_sin_taylor_lb t
    have hrc_tay : rc * gCircle t - s ≥ rc * (Real.pi / 2) * z * (1 - Real.pi * z) := by
      have h1 := mul_le_mul_of_nonneg_left htay (by linarith only [hrc_lo] : 0 ≤ rc)
      have hz_eq : t - 1 / 3 = z := rfl
      rw [hz_eq] at h1
      have h2 : rc * (gCircle t - Real.sqrt 3 / 2) = rc * gCircle t - s := by dsimp only [s]; ring
      have h3 : rc * (Real.pi / 2 * z * (1 - Real.pi * z)) = rc * (Real.pi / 2) * z * (1 - Real.pi * z) := by ring
      linarith only [h1, h2, h3]
    have hstep := mul_le_mul_of_nonneg_left hrc_tay (le_of_lt hcD)
    have hbrack : 0 ≤ D1 * (1 - Real.pi * z) - cf * Real.pi := by
      have h1mpz : 0.633 ≤ 1 - Real.pi * z := by nlinarith only [hz_le, hpi_lt, Real.pi_pos]
      nlinarith only [hband.2.1, hpi_lt, hcf_pos, h1mpz]
    have hquad_nn : 0 ≤ rc * (Real.pi / 2) * z ^ 2 * (D1 * (1 - Real.pi * z) - cf * Real.pi) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hrc_lo]) (by positivity)) (sq_nonneg z)) hbrack
    have hcomb : (cf + D1 * z) * (rc * (Real.pi / 2) * z * (1 - Real.pi * z)) -
        cf * rc * (Real.pi / 2) * z =
        rc * (Real.pi / 2) * z ^ 2 * (D1 * (1 - Real.pi * z) - cf * Real.pi) := by ring
    have hdiv3 : 0 ≤ (3 * cf * s - vt - bTet * k) / 3 := by linarith only [hband.1]
    linarith only [hdiv3, hstep, hcomb, hquad_nn]

private lemma t11_low_h_half_b_feas (R v h xe : ℝ)
    (hRv : (R = R0_val ∧ v = R1_val) ∨ (R = R1_val ∧ v = R2_val))
    (hh0 : 0 ≤ h) (hhigh : h < 2 * v - 1)
    (hxe0 : 0 ≤ xe) (hxe1 : xe ≤ 1 / 2)
    (hcos_lb : 2 * h ^ 2 / (1 - 2 * h ^ 2) ≤ Real.cos (Real.pi * xe))
    (hgt : v / R < tetRcirc h * gCircle xe)
    (hle_k_feas : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → tetRcirc h * gCircle t ≤ v / R →
      0 ≤ tetCapA h * (tetRcirc h * gCircle t) - tetVtilde h v * t +
        (bTet / 3 + ((tetCapA h + bTet / 3) * tetRcirc h * (Real.pi / 2) - tetVtilde h v) /
          (v / R - tetRcirc h * (Real.sqrt 3 / 2)) * (t - 1 / 3)) *
          (tetRcirc h * gCircle t - v / R))
    (hks_pos : 0 < v / R - tetRcirc h * (Real.sqrt 3 / 2)) :
    0 ≤ tetCapA h * (tetRcirc h * gCircle xe) - tetVtilde h v * xe +
      (bTet / 2) * (tetRcirc h * gCircle xe - v / R) := by
  have hpi_lt : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hband1 : h ≤ 225 / 1000 := by
    rcases hRv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [unfold R1_val at hhigh; unfold R2_val at hhigh] <;> linarith
  have hq0 : tetCapQ h = 0 := by unfold tetCapQ; simp only [hband1, ↓reduceIte]
  have hA_val : tetCapA h = 1 / 4 := by
    unfold tetCapA; simp only [hband1, ↓reduceIte]; norm_num
  have hvt_val : tetVtilde h v = v := by unfold tetVtilde; rw [hq0]; ring
  have hvk_sum : v + bTet * (v / R) = 1.35 := by
    rcases hRv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold R0_val R1_val bTet; norm_num
    · unfold R1_val R2_val bTet; norm_num
  rw [hA_val, hvt_val]
  have h13_lt : 1 / 3 < xe := by
    by_contra hle; push Not at hle
    have hgs : tetRcirc h * gCircle xe ≤ tetRcirc h * (Real.sqrt 3 / 2) := by
      unfold gCircle
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith only [hxe0, Real.pi_pos])
        (by nlinarith only [Real.pi_pos])
        (by nlinarith only [hle, Real.pi_pos])
    linarith only [hgt, hgs, hks_pos]
  have hcont : ContinuousOn (fun t => tetRcirc h * gCircle t) (Set.Icc (1 / 3) xe) := by
    unfold gCircle
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hg13 : tetRcirc h * gCircle (1 / 3) = tetRcirc h * (Real.sqrt 3 / 2) := by
    unfold gCircle; rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  rcases intermediate_value_Icc (le_of_lt h13_lt) hcont ⟨by linarith only [hg13, hks_pos], le_of_lt hgt⟩ with
    ⟨xk, hxk_mem, hxk_eq⟩
  have hxk_eq' : tetRcirc h * gCircle xk = v / R := hxk_eq
  have hxk_ge : 0 ≤ (1 / 4 + bTet / 2) * (tetRcirc h * gCircle xk) - v * xk - bTet * (v / R) / 2 := by
    have h1 := hle_k_feas xk (by linarith [hxk_mem.1]) (le_trans hxk_mem.2 hxe1) (le_of_eq hxk_eq')
    rw [hA_val, hvt_val, hxk_eq'] at h1
    rw [hxk_eq']
    linarith only [h1]
  set C := 2 * h ^ 2 / (1 - 2 * h ^ 2)
  have h1m2h2 : 0 < 1 - 2 * h ^ 2 := by nlinarith only [hh0, hband1]
  have hC_nn : 0 ≤ C := div_nonneg (by positivity) (le_of_lt h1m2h2)
  have hC_lt1 : C < 1 := by dsimp only [C]; rw [div_lt_one h1m2h2]; nlinarith only [hh0, hband1]
  set xstar := Real.arccos C / Real.pi
  have hxstar_le : xstar ≤ 1 / 2 := by
    dsimp only [xstar]; rw [div_le_iff₀ Real.pi_pos]
    have := Real.arccos_le_pi_div_two.mpr hC_nn
    linarith only [this]
  have hxe_le_xstar : xe ≤ xstar := by
    dsimp only [xstar]; rw [le_div_iff₀ Real.pi_pos, mul_comm xe Real.pi]
    have harc := Real.arccos_cos (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * xe)
      (by nlinarith [Real.pi_pos] : Real.pi * xe ≤ Real.pi)
    rw [← harc]; exact Real.arccos_le_arccos hcos_lb
  have hg_xstar : tetRcirc h * gCircle xstar = Real.sqrt ((2 - C - C ^ 2) / 2) := by
    unfold gCircle tetRcirc; dsimp only [xstar]
    rw [mul_div_cancel₀ _ (ne_of_gt Real.pi_pos), Real.sin_arccos,
      ← Real.sqrt_mul (by nlinarith only [hh0, hband1])]
    congr 1
    have hC_eq : 2 * h ^ 2 = C * (1 - 2 * h ^ 2) := (div_eq_iff (ne_of_gt h1m2h2)).mp rfl
    have hh2 : h ^ 2 = C / (2 * (1 + C)) := by
      rw [eq_div_iff (by linarith only [hC_nn])]; linarith only [hC_eq]
    rw [hh2]; field_simp [show 1 + C ≠ 0 by linarith only [hC_nn]]; ring
  have hxstar_ge : 0 ≤ (1 / 4 + bTet / 2) * (tetRcirc h * gCircle xstar) - v * xstar - bTet * (v / R) / 2 := by
    set lstar := Real.sqrt ((2 - C - C ^ 2) / 2)
    rw [hg_xstar]
    have hrew : (1 / 4 + bTet / 2) * lstar - v * xstar - bTet * (v / R) / 2 =
        v * (1 / 2 - xstar) - 0.675 * (1 - lstar) := by
      have hb_val : 1 / 4 + bTet / 2 = 0.675 := by unfold bTet; norm_num
      rw [hb_val]; linarith only [hvk_sum]
    rw [hrew]
    by_cases h0 : h = 0
    · have hC0 : C = 0 := by dsimp only [C]; rw [h0]; norm_num
      have hl1 : lstar = 1 := by dsimp only [lstar]; rw [hC0]; norm_num
      have hx12 : xstar = 1 / 2 := by
        dsimp only [xstar]; rw [hC0, Real.arccos_zero]; field_simp [ne_of_gt Real.pi_pos]
      rw [hl1, hx12]; norm_num
    · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm h0)
      have hC_pos : 0 < C := div_pos (by positivity) h1m2h2
      have hhalf_sub : C / Real.pi ≤ 1 / 2 - xstar := by
        dsimp only [xstar]
        have harc_eq : Real.pi / 2 - Real.arccos C = Real.arcsin C :=
          (Real.arcsin_eq_pi_div_two_sub_arccos C).symm
        have h1 : 1 / 2 - Real.arccos C / Real.pi = Real.arcsin C / Real.pi := by
          rw [← harc_eq]; field_simp [ne_of_gt Real.pi_pos]
        rw [h1]
        apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
        have hsin_le := Real.sin_le (Real.arcsin_nonneg.mpr hC_nn)
        rwa [Real.sin_arcsin (by linarith only [hC_nn]) (le_of_lt hC_lt1)] at hsin_le
      have hl_sq : lstar ^ 2 = (2 - C - C ^ 2) / 2 := Real.sq_sqrt (by nlinarith only [hC_nn, hC_lt1])
      have hl_nn : 0 ≤ lstar := Real.sqrt_nonneg _
      have h1ml : 1 - lstar = C * (1 + C) / (2 * (1 + lstar)) := by
        have hden : 1 + lstar ≠ 0 := by linarith only [hl_nn]
        field_simp [hden]; nlinarith only [hl_sq]
      have hstep_ineq : 0.675 * Real.pi * (1 + C) / (2 * (1 + lstar)) < v := by
        rcases hRv with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have hh_ub : h < 0.209 := by unfold R1_val at hhigh; linarith
          have hC_ub : C < 0.096 := by dsimp only [C]; rw [div_lt_iff₀ h1m2h2]; nlinarith only [hh0, hh_ub]
          have hl_lb : 0.973 < lstar := by
            dsimp only [lstar]; rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hC_nn, hC_ub]
          have hv_lb : 0.604 < R1_val := by unfold R1_val; norm_num
          rw [div_lt_iff₀ (by linarith only [hl_nn])]
          have hnum_ub : 0.675 * Real.pi * (1 + C) < 0.675 * (22 / 7) * (1 + 0.096) := by
            nlinarith only [hpi_lt, hC_ub, hC_nn, Real.pi_pos]
          nlinarith only [hnum_ub, hl_lb, hv_lb]
        · have hh_ub : h < 0.122 := by unfold R2_val at hhigh; linarith
          have hC_ub : C < 0.031 := by dsimp only [C]; rw [div_lt_iff₀ h1m2h2]; nlinarith only [hh0, hh_ub]
          have hl_lb : 0.991 < lstar := by
            dsimp only [lstar]; rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hC_nn, hC_ub]
          have hv_lb : 0.560 < R2_val := by unfold R2_val; norm_num
          rw [div_lt_iff₀ (by linarith only [hl_nn])]
          have hnum_ub : 0.675 * Real.pi * (1 + C) < 0.675 * (22 / 7) * (1 + 0.031) := by
            nlinarith only [hpi_lt, hC_ub, hC_nn, Real.pi_pos]
          nlinarith only [hnum_ub, hl_lb, hv_lb]
      have hv_pos : 0 < v := by
        rcases hRv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [unfold R1_val; unfold R2_val] <;> norm_num
      rw [h1ml]
      have hmul : 0.675 * (C * (1 + C) / (2 * (1 + lstar))) < v * (C / Real.pi) := by
        have h1 := mul_lt_mul_of_pos_right hstep_ineq (div_pos hC_pos Real.pi_pos)
        have hsimpl : 0.675 * Real.pi * (1 + C) / (2 * (1 + lstar)) * (C / Real.pi) =
            0.675 * (C * (1 + C) / (2 * (1 + lstar))) := by
          field_simp [ne_of_gt Real.pi_pos, show (1 : ℝ) + lstar ≠ 0 by linarith only [hl_nn]]
        rwa [hsimpl] at h1
      nlinarith only [hhalf_sub, hmul, hv_pos]
  by_cases hxeq : xk = xstar
  · have hxe_eq : xe = xstar := le_antisymm hxe_le_xstar (hxeq ▸ hxk_mem.2)
    rw [hxe_eq]; linarith only [hxstar_ge]
  · have hxk_lt_xstar : xk < xstar := lt_of_le_of_ne (le_trans hxk_mem.2 hxe_le_xstar) hxeq
    set tlam := (xstar - xe) / (xstar - xk)
    have htl0 : 0 ≤ tlam := div_nonneg (by linarith only [hxe_le_xstar]) (by linarith only [hxk_lt_xstar])
    have htl1 : tlam ≤ 1 := (div_le_one (by linarith only [hxk_lt_xstar])).mpr (by linarith only [hxk_mem.2])
    have hconv_x : tlam * xk + (1 - tlam) * xstar = xe := by
      dsimp only [tlam]; field_simp [show xstar - xk ≠ 0 by linarith only [hxk_lt_xstar]]; ring
    have hxk_Icc : xk ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith only [hxk_mem.1], le_trans (le_of_lt hxk_lt_xstar) hxstar_le⟩
    have hxstar_Icc : xstar ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith only [hxk_mem.1, hxk_lt_xstar], hxstar_le⟩
    have hconc := t11_gCircle_concave.2 hxk_Icc hxstar_Icc htl0 (sub_nonneg.mpr htl1) (by ring)
    simp only [smul_eq_mul] at hconc; rw [hconv_x] at hconc
    have h1 := mul_le_mul_of_nonneg_left hconc
      (mul_nonneg (by unfold bTet; norm_num : (0 : ℝ) ≤ 1 / 4 + bTet / 2) (Real.sqrt_nonneg (1 - h ^ 2)))
    have hrc_def : tetRcirc h = Real.sqrt (1 - h ^ 2) := rfl
    rw [← hrc_def] at h1
    have hcomb : 0 ≤ tlam * ((1 / 4 + bTet / 2) * (tetRcirc h * gCircle xk) - v * xk - bTet * (v / R) / 2) +
        (1 - tlam) * ((1 / 4 + bTet / 2) * (tetRcirc h * gCircle xstar) - v * xstar - bTet * (v / R) / 2) :=
      add_nonneg (mul_nonneg htl0 hxk_ge) (mul_nonneg (sub_nonneg.mpr htl1) hxstar_ge)
    have heq : 1 / 4 * (tetRcirc h * gCircle xe) - v * xe + bTet / 2 * (tetRcirc h * gCircle xe - v / R) =
        ((1 / 4 + bTet / 2) * tetRcirc h * gCircle xe -
          (1 / 4 + bTet / 2) * tetRcirc h * (tlam * gCircle xk + (1 - tlam) * gCircle xstar)) +
        (tlam * ((1 / 4 + bTet / 2) * (tetRcirc h * gCircle xk) - v * xk - bTet * (v / R) / 2) +
          (1 - tlam) * ((1 / 4 + bTet / 2) * (tetRcirc h * gCircle xstar) - v * xstar - bTet * (v / R) / 2)) +
        v * (tlam * xk + (1 - tlam) * xstar - xe) := by ring
    rw [heq, sub_eq_zero.mpr hconv_x, mul_zero, add_zero]
    linarith only [h1, hcomb]

theorem t11_qubit_tetrahedral_cap_certificate :
    (∀ h aOpp : ℝ, 0 < h → h ≤ 1 / 3 → h < aOpp → aOpp ≤ 1 →
      (aOpp - h) * (1 - h ^ 2) - 2 * h * Real.sqrt (1 - aOpp ^ 2) * Real.sqrt (1 - h ^ 2) ≥
        h ^ 2 * (aOpp + h) →
      3 * h - 4 * h ^ 3 ≤ aOpp) ∧
    (∀ h aOpp D : ℝ, 0 < h → h ≤ 1 / 3 → 3 * h - 4 * h ^ 3 ≤ aOpp → aOpp ≤ 1 → 0 < D →
      (aOpp - h) * D ^ 2 + 2 * h * Real.sqrt (1 - aOpp ^ 2) * D ≥ h ^ 2 * (aOpp + h) →
      2 * h ^ 2 / (1 - 2 * h ^ 2) ≤ D / Real.sqrt (1 - h ^ 2)) ∧
    (∀ q : ℝ, 0 ≤ q →
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(2 * q), Real.sqrt (2 * u)) = (4 / 3) * (q * Real.sqrt q)) ∧
    (∀ (R v : ℝ), ((R = R0_val ∧ v = R1_val) ∨ (R = R1_val ∧ v = R2_val)) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 3 →
        tetCapA h ≤ 1 / 4 - 4 * (tetCapQ h * Real.sqrt (tetCapQ h)) / (3 * Real.pi) ∧
        (0 < tetCapQ h → v < (3 * h - 4 * h ^ 3) * (1 - tetCapQ h)) ∧
        ∀ x : Fin 3 → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) → (∑ e, x e) = 1 →
          (∀ e, 2 * h ^ 2 / (1 - 2 * h ^ 2) ≤ Real.cos (Real.pi * x e)) →
          ((2 * v - 1 ≤ h ∧ ∃ e, v / R < tetRcirc h * gCircle (x e)) ∨
           ∃ p : Fin 3 → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = bTet ∧
             ∀ e, 0 ≤ tetCapA h * (tetRcirc h * gCircle (x e)) -
               tetVtilde h v * x e + p e * (tetRcirc h * gCircle (x e) - v / R))) := by
  refine ⟨t11_geom_aopp, t11_geom_D, t11_south_cap_integral, ?_⟩
  intro R v hRv h hh0 hh1
  have hpi_gt : 3.14159 < Real.pi := by linarith [Real.pi_gt_d6]
  have hv_le_R1 : v ≤ R1_val := by
    rcases hRv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact le_rfl
    · unfold R1_val R2_val; norm_num
  have hR1_lt : R1_val < 0.60430 := by unfold R1_val; norm_num
  have hA_bound : tetCapA h ≤ 1 / 4 - 4 * (tetCapQ h * Real.sqrt (tetCapQ h)) / (3 * Real.pi) := by
    unfold tetCapA tetCapQ
    split_ifs with h1 h2
    · norm_num
    · have hrt : Real.sqrt (3 / 100) < 174 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith only [hrt, hpi_gt]
    · have hrt : Real.sqrt (13 / 100) < 361 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith only [hrt, hpi_gt]
  have hcap_pos : 0 < tetCapQ h → v < (3 * h - 4 * h ^ 3) * (1 - tetCapQ h) := by
    intro hqpos
    have hmono_cubic : ∀ h0 : ℝ, 0 ≤ h0 → h0 ≤ h → 3 * h0 - 4 * h0 ^ 3 ≤ 3 * h - 4 * h ^ 3 := by
      intro h0 hh0' hle
      have hfact : (3 * h - 4 * h ^ 3) - (3 * h0 - 4 * h0 ^ 3) =
          (h - h0) * (3 - 4 * (h ^ 2 + h * h0 + h0 ^ 2)) := by ring
      have hquad : h ^ 2 + h * h0 + h0 ^ 2 ≤ 1 / 3 := by nlinarith only [hh0, hh1, hh0', hle]
      nlinarith only [hfact, hquad, hle]
    unfold tetCapQ at hqpos ⊢
    split_ifs at hqpos ⊢ with h1 h2
    · norm_num at hqpos
    · push Not at h1
      have hcub := hmono_cubic (225 / 1000) (by norm_num) (le_of_lt h1)
      have hnum : (0.61055 : ℝ) < (3 * (225 / 1000 : ℝ) - 4 * (225 / 1000 : ℝ) ^ 3) * (1 - 3 / 100) := by
        norm_num
      nlinarith only [hcub, hnum, hv_le_R1, hR1_lt]
    · push Not at h1 h2
      have hcub := hmono_cubic (260 / 1000) (by norm_num) (le_of_lt h2)
      have hnum : (0.61743 : ℝ) < (3 * (260 / 1000 : ℝ) - 4 * (260 / 1000 : ℝ) ^ 3) * (1 - 13 / 100) := by
        norm_num
      nlinarith only [hcub, hnum, hv_le_R1, hR1_lt]
  refine ⟨hA_bound, hcap_pos, ?_⟩
  intro x hx hsumx hcos_lb
  have hblk := t11_band_le_k_check R v h hRv hh0 hh1
  have hks_pos := hblk.1
  have hD1_pos := hblk.2.1
  have hAs_ge := hblk.2.2.1
  have hle_k_feas := hblk.2.2.2
  have hH2_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → 0 ≤ tetCapA h * (tetRcirc h * gCircle t) - tetVtilde h v * t := by
    intro t ht0 ht1
    have hconc := t11_gCircle_concave.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (show 0 ≤ 1 - 3 * t by linarith) (show 0 ≤ 3 * t by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconc
    have hg0 : gCircle 0 = 0 := by unfold gCircle; simp
    have hg13 : gCircle (1 / 3) = Real.sqrt 3 / 2 := by
      unfold gCircle; rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    rw [show 3 * t * (1 / 3) = t by ring, hg0, hg13, mul_zero, zero_add] at hconc
    have hA_nn : 0 ≤ tetCapA h := by unfold tetCapA; split_ifs <;> norm_num
    have hrc_nn : 0 ≤ tetRcirc h := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hconc (mul_nonneg hA_nn hrc_nn)
    nlinarith only [hmul, hAs_ge, ht0]
  by_cases hex : ∃ e : Fin 3, v / R < tetRcirc h * gCircle (x e)
  · by_cases hhigh : 2 * v - 1 ≤ h
    · exact Or.inl ⟨hhigh, hex⟩
    · right
      push Not at hhigh
      have hH3a : ∀ e : Fin 3, v / R < tetRcirc h * gCircle (x e) → 1 / 3 < x e := by
        intro e hgt; by_contra hle; push Not at hle
        have hgs : tetRcirc h * gCircle (x e) ≤ tetRcirc h * (Real.sqrt 3 / 2) := by
          unfold gCircle; apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [(hx e).1, Real.pi_pos])
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        linarith only [hgt, hgs, hks_pos]
      have hzero_le : ∀ e : Fin 3, tetRcirc h * gCircle (x e) ≤ v / R →
          0 ≤ tetCapA h * (tetRcirc h * gCircle (x e)) - tetVtilde h v * x e := by
        intro e hle
        set D1 := ((tetCapA h + bTet / 3) * tetRcirc h * (Real.pi / 2) - tetVtilde h v) /
          (v / R - tetRcirc h * (Real.sqrt 3 / 2))
        by_cases hneg : bTet / 3 + D1 * (x e - 1 / 3) < 0
        · have hb_pos : 0 < bTet := by unfold bTet; norm_num
          have hlt13 : x e ≤ 1 / 3 := by nlinarith only [hneg, hD1_pos, hb_pos]
          exact hH2_all (x e) (hx e).1 hlt13
        · push Not at hneg
          have h1 := hle_k_feas (x e) (hx e).1 (hx e).2 hle
          have h2 : (bTet / 3 + D1 * (x e - 1 / 3)) * (tetRcirc h * gCircle (x e) - v / R) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hneg (by linarith only [hle])
          linarith only [h1, h2]
      have hH3b : ∀ e : Fin 3, v / R < tetRcirc h * gCircle (x e) →
          0 ≤ tetCapA h * (tetRcirc h * gCircle (x e)) - tetVtilde h v * x e +
            (bTet / 2) * (tetRcirc h * gCircle (x e) - v / R) := fun e hgt =>
        t11_low_h_half_b_feas R v h (x e) hRv hh0 hhigh (hx e).1 (hx e).2 (hcos_lb e) hgt
          hle_k_feas hks_pos
      let S := Finset.univ.filter (fun e : Fin 3 => v / R < tetRcirc h * gCircle (x e))
      have hcard_le2 : S.card ≤ 2 := by
        by_contra hgt
        have hcard3 : S.card = 3 := by
          have hle3 : S.card ≤ 3 := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 3)) _
          omega
        have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard3)
        have hall : ∀ e : Fin 3, v / R < tetRcirc h * gCircle (x e) := fun e => by
          have hm : e ∈ S := by rw [hEq]; exact Finset.mem_univ e
          exact (Finset.mem_filter.mp hm).2
        have hgt1 : (1 : ℝ) < ∑ e : Fin 3, x e := by
          rw [Fin.sum_univ_three]
          linarith [hH3a 0 (hall 0), hH3a 1 (hall 1), hH3a 2 (hall 2)]
        linarith
      by_cases hS1 : S.card = 1
      · rcases Finset.card_eq_one.mp hS1 with ⟨e0, hSe0⟩
        have hm0 : e0 ∈ S := by rw [hSe0]; exact Finset.mem_singleton_self e0
        have he0_gt : v / R < tetRcirc h * gCircle (x e0) := (Finset.mem_filter.mp hm0).2
        have hother_le : ∀ e : Fin 3, e ≠ e0 → tetRcirc h * gCircle (x e) ≤ v / R := by
          intro e hne; by_contra hlt; push Not at hlt
          have hm : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩
          rw [hSe0, Finset.mem_singleton] at hm; exact hne hm
        refine ⟨fun e => if e = e0 then bTet else 0, ?_, ?_, ?_⟩
        · intro e; dsimp only; split_ifs <;> [unfold bTet; skip] <;> norm_num
        · simp
        · intro e; dsimp only
          by_cases he : e = e0
          · subst he; simp only [↓reduceIte]
            have h1 := hH3b e he0_gt
            have hb_pos : 0 < bTet := by unfold bTet; norm_num
            have h2 : (bTet / 2) * (tetRcirc h * gCircle (x e) - v / R) ≤
                bTet * (tetRcirc h * gCircle (x e) - v / R) :=
              mul_le_mul_of_nonneg_right (by linarith only [hb_pos]) (by linarith only [he0_gt])
            linarith only [h1, h2]
          · simp only [he, ↓reduceIte, zero_mul, add_zero]
            exact hzero_le e (hother_le e he)
      · have hcard_pos : 0 < S.card := by
          rcases hex with ⟨e, he⟩
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
        have hS2 : S.card = 2 := by omega
        have hcomp_card : Sᶜ.card = 1 := by
          have h := Finset.card_compl S; simp only [Fintype.card_fin] at h; omega
        rcases Finset.card_eq_one.mp hcomp_card with ⟨e0, hce0⟩
        have he0_le : tetRcirc h * gCircle (x e0) ≤ v / R := by
          have hm : e0 ∉ S := Finset.mem_compl.mp (by rw [hce0]; exact Finset.mem_singleton_self e0)
          by_contra hlt; push Not at hlt
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hlt⟩)
        have hother_gt : ∀ e : Fin 3, e ≠ e0 → v / R < tetRcirc h * gCircle (x e) := by
          intro e hne; by_contra hle
          have hm : e ∈ Sᶜ := Finset.mem_compl.mpr (fun hc => hle (Finset.mem_filter.mp hc).2)
          rw [hce0, Finset.mem_singleton] at hm; exact hne hm
        refine ⟨fun e => if e = e0 then 0 else bTet / 2, ?_, ?_, ?_⟩
        · intro e; dsimp only; split_ifs <;> [skip; unfold bTet] <;> norm_num
        · rw [Fin.sum_univ_three]; fin_cases e0 <;> simp
        · intro e; dsimp only
          by_cases he : e = e0
          · subst he; simp only [↓reduceIte, zero_mul, add_zero]; exact hzero_le e he0_le
          · simp only [he, ↓reduceIte]; exact hH3b e (hother_gt e he)
  · right
    push Not at hex
    set D1 := ((tetCapA h + bTet / 3) * tetRcirc h * (Real.pi / 2) - tetVtilde h v) /
      (v / R - tetRcirc h * (Real.sqrt 3 / 2))
    apply t11_scale_all_le (tetCapA h) (tetVtilde h v) (v / R) bTet x
      (fun e => tetRcirc h * gCircle (x e)) (fun e => bTet / 3 + D1 * (x e - 1 / 3))
      (by unfold bTet; norm_num)
    · rw [Fin.sum_univ_three] at hsumx ⊢
      have h : bTet / 3 + D1 * (x 0 - 1 / 3) + (bTet / 3 + D1 * (x 1 - 1 / 3)) +
          (bTet / 3 + D1 * (x 2 - 1 / 3)) = bTet + D1 * (x 0 + x 1 + x 2 - 1) := by ring
      rw [h, hsumx]; ring
    · exact hex
    · intro e; exact hle_k_feas (x e) (hx e).1 (hx e).2 (hex e)
    · intro e hneg
      have hb_pos : 0 < bTet := by unfold bTet; norm_num
      have hlt13 : x e ≤ 1 / 3 := by nlinarith only [hneg, hD1_pos, hb_pos]
      exact hH2_all (x e) (hx e).1 hlt13

end WernerSteeringBell
