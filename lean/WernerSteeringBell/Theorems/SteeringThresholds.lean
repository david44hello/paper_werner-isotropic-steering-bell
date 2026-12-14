-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Target 1 (`§2.2`--`§2.3`): Steering Thresholds and Gaussian-Update Moments

Proves `t01_steering_thresholds_and_gaussian_update`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators
open Filter MeasureTheory

private lemma integral_one_sub_mul_pow (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..(1 / (k : ℝ)), (1 - (k : ℝ) * t) ^ (d - 1)) =
      1 / ((k : ℝ) * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (k : ℝ)),
      HasDerivAt (fun x : ℝ => -((1 - (k : ℝ) * x) ^ d) / ((k : ℝ) * (d : ℝ)))
        ((1 - (k : ℝ) * t) ^ (d - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - (k : ℝ) * x) (-(k : ℝ)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (k : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - (k : ℝ) * x) ^ d)
        ((d : ℝ) * (1 - (k : ℝ) * t) ^ (d - 1) * (-(k : ℝ))) t :=
      (h1.pow d).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => -((1 - (k : ℝ) * x) ^ d) / ((k : ℝ) * (d : ℝ)))
        (-((d : ℝ) * (1 - (k : ℝ) * t) ^ (d - 1) * (-(k : ℝ))) / ((k : ℝ) * (d : ℝ))) t :=
      (h2.neg).div_const ((k : ℝ) * (d : ℝ))
    convert h3 using 1
    field_simp [hd_pos.ne', hk_pos.ne']
  have hint : IntervalIntegrable (fun t : ℝ => (1 - (k : ℝ) * t) ^ (d - 1)) volume 0 (1 / (k : ℝ)) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h0 : (1 : ℝ) - (k : ℝ) * (1 / (k : ℝ)) = 0 := by field_simp [hk_ne]; ring
  rw [h0, zero_pow (by omega : d ≠ 0)]
  simp only [neg_zero, zero_div, mul_zero, sub_zero, one_pow, zero_sub, neg_div, neg_neg]

private lemma alt_choose_div_sum (d : ℕ) :
    (∑ k ∈ Finset.Icc 1 d, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose d k : ℝ) / (k : ℝ)) =
      harmonicNum d := by
  induction d with
  | zero =>
    simp [harmonicNum]
  | succ n ih =>
    have hstep : harmonicNum (n + 1) = harmonicNum n + 1 / ((n : ℝ) + 1) := by
      simp [harmonicNum, Finset.sum_range_succ]
    rw [hstep, ← ih]
    have hsplit :
        (∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ) / (k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ) / (k : ℝ)) +
          ((-1 : ℝ) ^ (n + 2)) * (Nat.choose (n + 1) (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      ring
    rw [hsplit]
    have hpascal :
        (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ) / (k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose n k : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose n (k - 1) : ℝ) / (k : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_tsub_cancel_right]
      ring
    rw [hpascal, add_assoc]
    congr 1
    have hterm :
        (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1)) * (Nat.choose n (k - 1) : ℝ) / (k : ℝ)) +
          ((-1 : ℝ) ^ (n + 2)) * (Nat.choose (n + 1) (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose n (k - 1) : ℝ) / (k : ℝ) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), Nat.choose_self,
        Nat.add_sub_cancel, Nat.choose_self]
      ring
    rw [hterm]
    have hrew :
        (∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose n (k - 1) : ℝ) / (k : ℝ)) =
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hnat : (n + 1) * Nat.choose n m = (m + 1) * Nat.choose (n + 1) (m + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq n m
      have hreal : ((n : ℝ) + 1) * (Nat.choose n m : ℝ) =
          ((m : ℝ) + 1) * (Nat.choose (n + 1) (m + 1) : ℝ) := by
        exact_mod_cast hnat
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
      field_simp [hn0, hm0]
      linarith [mul_comm (((-1 : ℝ) ^ (m + 1 + 1))) (((n : ℝ) + 1) * (Nat.choose n m : ℝ)), hreal]
    rw [hrew]
    have hbinom :
        (∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ)) = 1 := by
      have hzero : ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) = 0 := by
        have h := (add_pow (-1 : ℝ) (1 : ℝ) (n + 1)).symm
        simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
        exact h
      rw [Finset.sum_range_succ'] at hzero
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hzero
      have hshift :
          (∑ k ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (k + 1)) * (Nat.choose (n + 1) k : ℝ)) =
          -(∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega
        · intro a ha b hb hab; simp [Finset.mem_Icc] at ha hb; omega
        · intro b hb; refine ⟨b + 1, ?_, by omega⟩; simp [Finset.mem_range] at hb; simp [Finset.mem_Icc]; omega
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          simp only [add_tsub_cancel_right]
          rw [pow_succ (-1 : ℝ) (m + 1)]
          ring
      linarith
    rw [hbinom, mul_one]

private lemma isoProjThreshold_bounds (d : ℕ) (hd : 2 ≤ d) :
    0 < isoProjThreshold d ∧ isoProjThreshold d ≤ 1 / 2 := by
  unfold isoProjThreshold harmonicNum
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsum : (∑ k ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + 1)) - 1 =
      ∑ k ∈ Finset.Ico 1 d, (1 : ℝ) / ((k : ℝ) + 1) := by
    have hr : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext x; simp [Finset.mem_range, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp [Finset.mem_Ico])]
    norm_num
  rw [hsum]
  constructor
  · apply div_pos _ hd1
    have hmem : 1 ∈ Finset.Ico 1 d := by simp [Finset.mem_Ico]; omega
    exact Finset.sum_pos (fun k _ => by positivity) ⟨1, hmem⟩
  · rw [div_le_iff₀ hd1]
    have hle : ∑ k ∈ Finset.Ico 1 d, (1 : ℝ) / ((k : ℝ) + 1) ≤
        ∑ _k ∈ Finset.Ico 1 d, (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hk).1
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc
      ∑ k ∈ Finset.Ico 1 d, (1 : ℝ) / ((k : ℝ) + 1)
          ≤ ∑ _k ∈ Finset.Ico 1 d, (1 / 2 : ℝ) := hle
      _ = ((Finset.Ico 1 d).card : ℝ) * (1 / 2) := by simp
      _ = ((d - 1 : ℕ) : ℝ) * (1 / 2) := by simp
      _ = (1 / 2) * ((d : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring

private lemma gaussian_stop_hasSum (β : ℝ) (hβ : 0 < β) :
    HasSum (fun k : ℕ => (k : ℝ) * (1 - Real.exp (-β)) * Real.exp (-(k : ℝ) * β))
      (1 / (Real.exp β - 1)) := by
  set r : ℝ := Real.exp (-β) with hr_def
  have hr_pos : 0 < r := Real.exp_pos (-β)
  have hr_lt : r < 1 := by
    rw [hr_def, Real.exp_lt_one_iff]; linarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hgeom : HasSum (fun k : ℕ => (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hscaled := hgeom.mul_left (1 - r)
  have hval : (1 - r) * (r / (1 - r) ^ 2) = 1 / (Real.exp β - 1) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have hexp : Real.exp β - 1 ≠ 0 := by
      have : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
      linarith
    have hinv : r = (Real.exp β)⁻¹ := by rw [hr_def, Real.exp_neg]
    rw [hinv] at h1r ⊢
    field_simp [h1r, hexp, (Real.exp_pos β).ne']
  rw [hval] at hscaled
  refine hscaled.congr_fun ?_
  intro k
  have hpow : r ^ k = Real.exp (-(k : ℝ) * β) := by
    rw [hr_def, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hpow]; ring

theorem t01_steering_thresholds_and_gaussian_update :
    (∀ d : ℕ, 2 ≤ d →
      (∫ t in (0 : ℝ)..(1 / (d : ℝ)), (1 - (d : ℝ) * t) ^ (d - 1)) = 1 / ((d : ℝ) ^ 2) ∧
      (∑ k ∈ Finset.Icc 1 d,
        ((-1 : ℝ) ^ (k + 1)) * (Nat.choose d k : ℝ) *
          (∫ t in (0 : ℝ)..(1 / (k : ℝ)), (1 - (k : ℝ) * t) ^ (d - 1))) =
        harmonicNum d / (d : ℝ) ∧
      0 < wernerProjThreshold d ∧ wernerProjThreshold d < 1 ∧
      0 < isoProjThreshold d ∧ isoProjThreshold d ≤ 1 / 2) ∧
    wernerProjThreshold 2 = 1 / 2 ∧ isoProjThreshold 2 = 1 / 2 ∧
    wernerProjThreshold 3 = 2 / 3 ∧ isoProjThreshold 3 = 5 / 12 ∧
    (∀ β : ℝ, 0 < β →
      0 < gaussianFactor β ∧ gaussianFactor β < 1 ∧
      (∫ t in (0 : ℝ)..β, t * Real.exp (-t)) / (1 - Real.exp (-β)) = 1 - gaussianFactor β ∧
      HasSum (fun k : ℕ => (k : ℝ) * (1 - Real.exp (-β)) * Real.exp (-(k : ℝ) * β))
        (1 / (Real.exp β - 1))) ∧
    Tendsto gaussianFactor (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    (∀ (d : ℕ) (_hd : 2 ≤ d) (β : ℝ) (_hβ : 0 < β) (P : Matrix (Fin d) (Fin d) ℂ),
      (1 : Matrix (Fin d) (Fin d) ℂ) -
        ((gaussianFactor β : ℂ) • P) +
        ((gaussianFactor β : ℂ) • (((1 : ℂ) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      (1 : Matrix (Fin d) (Fin d) ℂ) +
        (gaussianFactor β : ℂ) • (((1 : ℂ) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - P)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmin : (∫ t in (0 : ℝ)..(1 / (d : ℝ)), (1 - (d : ℝ) * t) ^ (d - 1)) = 1 / ((d : ℝ) ^ 2) := by
      rw [integral_one_sub_mul_pow d d hd1 hd1, sq]
    have hmax :
        (∑ k ∈ Finset.Icc 1 d,
          ((-1 : ℝ) ^ (k + 1)) * (Nat.choose d k : ℝ) *
            (∫ t in (0 : ℝ)..(1 / (k : ℝ)), (1 - (k : ℝ) * t) ^ (d - 1))) =
        harmonicNum d / (d : ℝ) := by
      have h1 :
          (∑ k ∈ Finset.Icc 1 d,
            ((-1 : ℝ) ^ (k + 1)) * (Nat.choose d k : ℝ) *
              (∫ t in (0 : ℝ)..(1 / (k : ℝ)), (1 - (k : ℝ) * t) ^ (d - 1))) =
          (∑ k ∈ Finset.Icc 1 d,
            ((-1 : ℝ) ^ (k + 1)) * (Nat.choose d k : ℝ) / (k : ℝ)) / (d : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [integral_one_sub_mul_pow d k hd1 hk1]
        ring
      rw [h1, alt_choose_div_sum d]
    have hw_pos : 0 < wernerProjThreshold d := by
      unfold wernerProjThreshold
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hw_lt : wernerProjThreshold d < 1 := by
      unfold wernerProjThreshold
      have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
      linarith
    exact ⟨hmin, hmax, hw_pos, hw_lt, isoProjThreshold_bounds d hd⟩
  · unfold wernerProjThreshold; norm_num
  · unfold isoProjThreshold harmonicNum; simp [Finset.sum_range_succ]; norm_num
  · unfold wernerProjThreshold; norm_num
  · unfold isoProjThreshold harmonicNum; simp [Finset.sum_range_succ]; norm_num
  · intro β hβ
    have hexp_gt : β + 1 < Real.exp β := by
      have := Real.add_one_lt_exp (ne_of_gt hβ)
      linarith
    have hden_pos : 0 < Real.exp β - 1 := by linarith
    have hc_pos : 0 < gaussianFactor β := div_pos hβ hden_pos
    have hc_lt : gaussianFactor β < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have hint : (∫ t in (0 : ℝ)..β, t * Real.exp (-t)) / (1 - Real.exp (-β)) =
        1 - gaussianFactor β := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) β,
          HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x)) (t * Real.exp (-t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) t :=
          ((hasDerivAt_id t).add_const (1 : ℝ)).neg
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
          ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
        convert h1.mul h2 using 1
        ring
      have hI : IntervalIntegrable (fun t : ℝ => t * Real.exp (-t)) volume 0 β :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hI]
      simp only [zero_add, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
      unfold gaussianFactor
      have hne1 : 1 - Real.exp (-β) ≠ 0 := by
        have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      rw [Real.exp_neg] at hne1 ⊢
      field_simp [hne1, hden_pos.ne', (Real.exp_pos β).ne']
      ring
    exact ⟨hc_pos, hc_lt, hint, gaussian_stop_hasSum β hβ⟩
  · have hslope : Tendsto (fun β : ℝ => (Real.exp β - 1) / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using h0
    have hinv := hslope.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp [gaussianFactor, inv_div]
  · intro d _ β _ P
    rw [smul_sub]
    abel

end WernerSteeringBell
