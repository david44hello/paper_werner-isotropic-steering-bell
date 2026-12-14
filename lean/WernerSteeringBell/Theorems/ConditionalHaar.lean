-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Target 5 (`§4.1`): Conditional Haar Moment Bound

Proves `t05_conditional_haar_moment_bound`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators
open MeasureTheory

theorem t05_conditional_haar_moment_bound :
    (∀ (d : ℕ) (ε : ℝ), 3 ≤ d → 0 < ε → ε ≤ 1 / 100 →
      let w : ℝ := 1 - 1 / (d : ℝ)
      (∫ y in (0 : ℝ)..(ε / (1 + ε)),
        (ε - (1 + ε) * y) ^ 2 * (w * (1 - y / (d : ℝ)) ^ (d - 2))) ≤
        w * ε ^ 3 / (3 * (1 + ε))) ∧
    (∀ (d : ℕ) (q y : ℝ), 3 ≤ d → 0 ≤ q → q ≤ 1 → 0 ≤ y → y ≤ 1 →
      condHaarSecondMoment d q y ≤ 2 / (1 - 1 / (d : ℝ))) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (ε : ℝ) (b Y : ι → ℝ),
      3 ≤ d → 0 < ε → ε ≤ 1 / 100 →
      (∀ k, 0 ≤ b k) → (∑ k, b k) = 1 →
      (∀ k, 0 ≤ Y k ∧ Y k ≤ (d : ℝ)) → (∑ k, b k * Y k) = 1 →
      let w : ℝ := 1 - 1 / (d : ℝ)
      let n : ι → ℝ := fun k => posPart (ε - (1 + ε) * Y k)
      let S : Finset ι := Finset.univ.filter (fun k => 0 < n k)
      let M : ℝ := ∑ k ∈ S, b k
      let Z : ℝ := ∑ k, b k * n k
      M ≤ w * (1 + ε) ∧ Z ^ 2 ≤ w * (1 + ε) * (∑ k, b k * (n k) ^ 2)) ∧
    (∀ (d : ℕ) (ε : ℝ), 3 ≤ d → 0 < ε → ε ≤ 1 / 100 →
      let w : ℝ := 1 - 1 / (d : ℝ)
      (w * ε ^ 3 / 3) * (1 / (1 + ε) + 2 * (1 + ε) ^ 2) ≤ (condHaarVB d ε) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d ε hd hε0 hε1
    set w : ℝ := 1 - 1 / (d : ℝ)
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hw_nn : 0 ≤ w := by
      unfold w
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
      linarith
    have h1ε : 0 < 1 + ε := by linarith
    have hab : (0 : ℝ) ≤ ε / (1 + ε) := by positivity
    have hint1 : IntervalIntegrable
        (fun y : ℝ => (ε - (1 + ε) * y) ^ 2 * (w * (1 - y / (d : ℝ)) ^ (d - 2)))
        volume 0 (ε / (1 + ε)) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hint2 : IntervalIntegrable
        (fun y : ℝ => (ε - (1 + ε) * y) ^ 2 * w)
        volume 0 (ε / (1 + ε)) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hmono :
        (∫ y in (0 : ℝ)..(ε / (1 + ε)),
          (ε - (1 + ε) * y) ^ 2 * (w * (1 - y / (d : ℝ)) ^ (d - 2))) ≤
        (∫ y in (0 : ℝ)..(ε / (1 + ε)), (ε - (1 + ε) * y) ^ 2 * w) := by
      refine intervalIntegral.integral_mono_on hab hint1 hint2 ?_
      intro y hy
      have hy0 : 0 ≤ y := hy.1
      have hy1 : y ≤ ε / (1 + ε) := hy.2
      have hyd : y / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]
        have : ε / (1 + ε) ≤ 1 := by rw [div_le_one h1ε]; linarith
        linarith
      have hpow : (1 - y / (d : ℝ)) ^ (d - 2) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [div_nonneg hy0 hd_pos.le])
      have hfac : w * (1 - y / (d : ℝ)) ^ (d - 2) ≤ w := by nlinarith
      exact mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
    have heval : (∫ y in (0 : ℝ)..(ε / (1 + ε)), (ε - (1 + ε) * y) ^ 2 * w) =
        w * ε ^ 3 / (3 * (1 + ε)) := by
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (ε / (1 + ε)),
          HasDerivAt (fun x : ℝ => -((ε - (1 + ε) * x) ^ 3) * w / (3 * (1 + ε)))
            ((ε - (1 + ε) * y) ^ 2 * w) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ => ε - (1 + ε) * x) (-(1 + ε)) y :=
          ((hasDerivAt_const y ε).sub ((hasDerivAt_id y).const_mul (1 + ε))).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => (ε - (1 + ε) * x) ^ 3)
            (3 * (ε - (1 + ε) * y) ^ 2 * (-(1 + ε))) y :=
          (h1.pow 3).congr_deriv (by ring)
        have h3 : HasDerivAt (fun x : ℝ => -((ε - (1 + ε) * x) ^ 3) * w / (3 * (1 + ε)))
            (-(3 * (ε - (1 + ε) * y) ^ 2 * (-(1 + ε))) * w / (3 * (1 + ε))) y :=
          ((h2.neg).mul_const w).div_const (3 * (1 + ε))
        convert h3 using 1
        field_simp [h1ε.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
      have htop : ε - (1 + ε) * (ε / (1 + ε)) = 0 := by field_simp [h1ε.ne']; ring
      rw [htop]
      simp only [zero_pow (by norm_num : 3 ≠ 0), neg_zero, zero_mul, zero_div, mul_zero,
        sub_zero, zero_sub]
      ring
    linarith
  · intro d q y hd hq0 hq1 hy0 hy1
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    set M : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
    have hM_eq : 2 / (1 - 1 / (d : ℝ)) = M := by
      unfold M; field_simp [hd_pos.ne', hd1_pos.ne']
    rw [hM_eq]
    have h1 : y ^ 2 ≤ M := by
      unfold M
      rw [le_div_iff₀ hd1_pos]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : 2 * (y * ((d : ℝ) - y) / ((d : ℝ) - 1)) ≤ M := by
      unfold M
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hd1_pos]
      nlinarith
    have h3 : 2 * ((d : ℝ) - y) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) ≤ M := by
      unfold M
      rw [div_le_div_iff₀ (mul_pos hd_pos hd1_pos) hd1_pos]
      have hdy : ((d : ℝ) - y) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hpart : q ^ 2 + 2 * q * (1 - q) + (1 - q) ^ 2 = 1 := by ring
    unfold condHaarSecondMoment
    have ht1 : q ^ 2 * y ^ 2 ≤ q ^ 2 * M := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
    have ht2 : 4 * q * (1 - q) * (y * ((d : ℝ) - y) / ((d : ℝ) - 1)) ≤ (2 * q * (1 - q)) * M := by
      have hnn : 0 ≤ 2 * q * (1 - q) := by nlinarith
      calc
        4 * q * (1 - q) * (y * ((d : ℝ) - y) / ((d : ℝ) - 1))
            = (2 * q * (1 - q)) * (2 * (y * ((d : ℝ) - y) / ((d : ℝ) - 1))) := by ring
        _ ≤ (2 * q * (1 - q)) * M := mul_le_mul_of_nonneg_left h2 hnn
    have ht3 : (1 - q) ^ 2 * (2 * ((d : ℝ) - y) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1))) ≤
        (1 - q) ^ 2 * M := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - q))
    calc
      q ^ 2 * y ^ 2 + 4 * q * (1 - q) * (y * ((d : ℝ) - y) / ((d : ℝ) - 1)) +
          (1 - q) ^ 2 * (2 * ((d : ℝ) - y) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)))
          ≤ q ^ 2 * M + (2 * q * (1 - q)) * M + (1 - q) ^ 2 * M := by linarith
      _ = (q ^ 2 + 2 * q * (1 - q) + (1 - q) ^ 2) * M := by ring
      _ = M := by rw [hpart, one_mul]
  · intro ι _ _ d ε b Y hd hε0 _hε1 hb_nn hb_sum hY hY_sum
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have h1ε : 0 < 1 + ε := by linarith
    set w : ℝ := 1 - 1 / (d : ℝ)
    set n : ι → ℝ := fun k => posPart (ε - (1 + ε) * Y k)
    set S : Finset ι := Finset.univ.filter (fun k => 0 < n k)
    set Sc : Finset ι := Finset.univ.filter (fun k => ¬ 0 < n k)
    set M : ℝ := ∑ k ∈ S, b k
    set Z : ℝ := ∑ k, b k * n k
    have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun k _ => hb_nn k)
    have hSc_sum : ∑ k ∈ Sc, b k = 1 - M := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < n k) b
      rw [hb_sum] at hsp
      linarith
    have hS_bound : ∑ k ∈ S, b k * Y k ≤ M * (ε / (1 + ε)) := by
      calc
        ∑ k ∈ S, b k * Y k
            ≤ ∑ k ∈ S, b k * (ε / (1 + ε)) := by
              refine Finset.sum_le_sum ?_
              intro k hk
              have hnk : 0 < n k := (Finset.mem_filter.mp hk).2
              have hlt : 0 < ε - (1 + ε) * Y k := by
                unfold n posPart at hnk
                by_contra hle
                rw [max_eq_right (not_lt.mp hle)] at hnk
                linarith
              have hYk : Y k ≤ ε / (1 + ε) := by
                rw [le_div_iff₀ h1ε]; linarith
              exact mul_le_mul_of_nonneg_left hYk (hb_nn k)
        _ = M * (ε / (1 + ε)) := by rw [← Finset.sum_mul]
    have hSc_bound : ∑ k ∈ Sc, b k * Y k ≤ (1 - M) * (d : ℝ) := by
      calc
        ∑ k ∈ Sc, b k * Y k
            ≤ ∑ k ∈ Sc, b k * (d : ℝ) :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hY k).2 (hb_nn k))
        _ = (∑ k ∈ Sc, b k) * (d : ℝ) := by rw [← Finset.sum_mul]
        _ = (1 - M) * (d : ℝ) := by rw [hSc_sum]
    have h1_le : 1 ≤ M * (ε / (1 + ε)) + (1 - M) * (d : ℝ) := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < n k)
        (fun k => b k * Y k)
      rw [hY_sum] at hsp
      linarith
    have hM_le : M ≤ w * (1 + ε) := by
      have hmul : (1 + ε) * 1 ≤ (1 + ε) * (M * (ε / (1 + ε)) + (1 - M) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le h1ε.le
      have hrew : (1 + ε) * (M * (ε / (1 + ε)) + (1 - M) * (d : ℝ)) =
          M * ε + (1 - M) * (1 + ε) * (d : ℝ) := by
        field_simp [h1ε.ne']
      rw [hrew] at hmul
      have hMd : M * (d : ℝ) ≤ ((d : ℝ) - 1) * (1 + ε) := by
        nlinarith [mul_nonneg hM_nn hε0.le]
      have hw_eq : w * (1 + ε) = ((d : ℝ) - 1) * (1 + ε) / (d : ℝ) := by
        unfold w; field_simp [hd_pos.ne']
      rw [hw_eq, le_div_iff₀ hd_pos]
      exact hMd
    have hZ_eq : Z = ∑ k ∈ S, b k * n k := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < n k)
        (fun k => b k * n k)).symm
      have hzero : ∑ k ∈ Sc, b k * n k = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k hk
        have hle : n k ≤ 0 := not_lt.mp (Finset.mem_filter.mp hk).2
        have hnn : 0 ≤ n k := le_max_right _ _
        have h0 : n k = 0 := le_antisymm hle hnn
        rw [h0, mul_zero]
      change (∑ k, b k * n k) = ∑ k ∈ S, b k * n k
      rw [hsp]
      change (∑ k ∈ S, b k * n k) + (∑ k ∈ Sc, b k * n k) = ∑ k ∈ S, b k * n k
      rw [hzero, add_zero]
    have hCS : Z ^ 2 ≤ M * (∑ k ∈ S, b k * (n k) ^ 2) := by
      rw [hZ_eq]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun k => Real.sqrt (b k)) (fun k => Real.sqrt (b k) * n k)
      have hL : ∑ k ∈ S, Real.sqrt (b k) * (Real.sqrt (b k) * n k) = ∑ k ∈ S, b k * n k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hb_nn k)]
      have hR1 : ∑ k ∈ S, (Real.sqrt (b k)) ^ 2 = M := by
        refine Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hb_nn k))
      have hR2 : ∑ k ∈ S, (Real.sqrt (b k) * n k) ^ 2 = ∑ k ∈ S, b k * (n k) ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, Real.sq_sqrt (hb_nn k)]
      rw [hL, hR1, hR2] at h1
      exact h1
    have hS_le_univ : ∑ k ∈ S, b k * (n k) ^ 2 ≤ ∑ k, b k * (n k) ^ 2 := by
      refine Finset.sum_le_univ_sum_of_nonneg ?_
      intro k; exact mul_nonneg (hb_nn k) (sq_nonneg _)
    have hZ_bound : Z ^ 2 ≤ w * (1 + ε) * (∑ k, b k * (n k) ^ 2) := by
      calc
        Z ^ 2 ≤ M * (∑ k ∈ S, b k * (n k) ^ 2) := hCS
        _ ≤ M * (∑ k, b k * (n k) ^ 2) := mul_le_mul_of_nonneg_left hS_le_univ hM_nn
        _ ≤ (w * (1 + ε)) * (∑ k, b k * (n k) ^ 2) :=
          mul_le_mul_of_nonneg_right hM_le
            (Finset.sum_nonneg (fun k _ => mul_nonneg (hb_nn k) (sq_nonneg _)))
    exact ⟨hM_le, hZ_bound⟩
  · intro d ε hd hε0 _hε1
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set w : ℝ := 1 - 1 / (d : ℝ)
    have hw_nn : 0 ≤ w := by
      unfold w
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
      linarith
    have hVB_sq : (condHaarVB d ε) ^ 2 = w * (1 + ε) ^ 2 * ε ^ 3 := by
      unfold condHaarVB
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw_nn, Real.sq_sqrt hε0.le]
      ring
    rw [hVB_sq]
    have h1ε : 0 < 1 + ε := by linarith
    have hinv : 1 / (1 + ε) ≤ (1 + ε) ^ 2 := by
      rw [div_le_iff₀ h1ε]
      nlinarith
    nlinarith [mul_nonneg hw_nn (pow_nonneg hε0.le 3)]

end WernerSteeringBell
