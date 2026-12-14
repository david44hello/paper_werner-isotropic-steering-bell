-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Tactic

/-!
# Target 6 (Theorem 1.2 & Corollary 5.1, `§4.2`--`§4.3`, `§5.4`): Uniform High-Dimensional Bounds

Proves `t06_highd_uniform_and_qutrit_bounds`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators

private lemma isoProjThreshold_le_half' (d : ℕ) (hd : 2 ≤ d) :
    isoProjThreshold d ≤ 1 / 2 := by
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
  rw [hsum, div_le_iff₀ hd1]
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
    _ = ((d - 1 : ℕ) : ℝ) * (1 / 2) := by simp
    _ = (1 / 2) * ((d : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring

theorem t06_highd_uniform_and_qutrit_bounds :
    (∀ d : ℕ, 3 ≤ d →
      let w : ℝ := 1 - 1 / (d : ℝ)
      let ε : ℝ := 1 / (196 * (d : ℝ))
      let VB : ℝ := condHaarVB d ε
      let L : ℝ := (1 + ε) / (1 + (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * VB)
      1 + 1 / (588 * (d : ℝ)) ≤ L ∧
      (1 : ℝ) / 882 ≤ (wernerProjThreshold d * (1 + 1 / (588 * (d : ℝ))) - wernerProjThreshold d) /
        (1 - wernerProjThreshold d) ∧
      wernerProjThreshold d * (1 + 1 / (588 * (d : ℝ))) < 1 ∧
      isoProjThreshold d * (1 + 1 / (588 * (d : ℝ))) < 1) ∧
    (∀ d : ℕ, 3 ≤ d →
      let w : ℝ := 1 - 1 / (d : ℝ)
      let ε : ℝ := 1 / (121 * (d : ℝ))
      let VB : ℝ := condHaarVB d ε
      let T : ℝ := (2 * w) ^ 2 * (25 / 14) * Real.sqrt ((d : ℝ) - 1) * VB
      let L : ℝ := (1 + ε) / (1 + T)
      T < (66 / 100) * ε ∧
      1 + 1 / (363 * (d : ℝ)) ≤ L ∧
      wernerProjThreshold d * (1 + 1 / (363 * (d : ℝ))) < 1 ∧
      isoProjThreshold d * (1 + 1 / (363 * (d : ℝ))) < 1) ∧
    (∀ d : ℕ, 3 ≤ d →
      let δ : ℝ := 1 / (64 * ((d : ℝ) ^ 6))
      let α : ℝ := ((d : ℝ) ^ 2) * δ
      let ε : ℝ := δ / (256 * (d : ℝ))
      let κ : ℝ := (d : ℝ) * α ^ 2 / 16
      let UA : ℝ := Real.sqrt ((d : ℝ) * (1 + α) / δ)
      let VB : ℝ := condHaarVB d ε
      let L : ℝ := (1 - κ) * (1 + ε) / (1 + (8 * UA + 1) * VB)
      κ = ε / 4 ∧ (8 * UA + 1) * VB < (51 / 100) * ε ∧
      1 + 1 / (81920 * ((d : ℝ) ^ 7)) ≤ L) ∧
    (let w : ℝ := 2 / 3
     let ε : ℝ := 81 / 10000
     let VB : ℝ := condHaarVB 3 ε
     (66863 / 100000 : ℝ) < (2 / 3) * ((1 + ε) / (1 + (8 * w * Real.sqrt 2 + 1) * VB))) ∧
    (let δ : ℝ := 3 / 10000
     let α : ℝ := 6 * δ
     let ε : ℝ := 4 / 1000000
     let κ : ℝ := 3 * α ^ 2 / 16
     let VB : ℝ := condHaarVB 3 ε
     Real.sqrt (3 * (1 + α) / δ - 1) < 101 ∧
     Real.sqrt 8 < 3 ∧
     (2 / 3 : ℝ) + 44 / 100000000 < (2 / 3) * ((1 - κ) * (1 + ε) / (1 + 417 * VB))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: PVM × POVM for all d ≥ 3
    intro d hd
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set w : ℝ := 1 - 1 / (d : ℝ)
    set ε : ℝ := 1 / (196 * (d : ℝ))
    set VB : ℝ := condHaarVB d ε
    have hw_pos : 0 < w := by
      unfold w; rw [sub_pos, div_lt_one hd_pos]; linarith
    have hw_lt1 : w < 1 := by
      unfold w; have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos; linarith
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 100 := by
      unfold ε; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hVB_nn : 0 ≤ VB := by unfold VB condHaarVB; positivity
    have hcoef_le : (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * Real.sqrt w ≤ 9 * Real.sqrt (d : ℝ) := by
      have hsqw : Real.sqrt w ≤ 1 := by
        calc Real.sqrt w ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hw_lt1.le
        _ = 1 := Real.sqrt_one
      have hsqd1 : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1_le : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have h8w : 8 * w * Real.sqrt ((d : ℝ) - 1) ≤ 8 * Real.sqrt (d : ℝ) := by
        have : w * Real.sqrt ((d : ℝ) - 1) ≤ 1 * Real.sqrt (d : ℝ) :=
          mul_le_mul hw_lt1.le hsqd1 (Real.sqrt_nonneg _) (by norm_num)
        linarith
      calc
        (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * Real.sqrt w
            ≤ (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * 1 :=
              mul_le_mul_of_nonneg_left hsqw (by positivity)
        _ ≤ 8 * Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) := by linarith
        _ = 9 * Real.sqrt (d : ℝ) := by ring
    have hsq_dε : Real.sqrt (d : ℝ) * Real.sqrt ε = 1 / 14 := by
      unfold ε
      rw [← Real.sqrt_mul hd_pos.le]
      have h1 : (d : ℝ) * (1 / (196 * (d : ℝ))) = (1 / 14 : ℝ) ^ 2 := by
        field_simp [hd_pos.ne']; norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    have hexcess : (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * VB ≤ (9 / 14) * (1 + ε) * ε := by
      unfold VB condHaarVB
      calc
        (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * (Real.sqrt w * (1 + ε) * (ε * Real.sqrt ε))
            = ((8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * Real.sqrt w) * ((1 + ε) * (ε * Real.sqrt ε)) := by ring
        _ ≤ (9 * Real.sqrt (d : ℝ)) * ((1 + ε) * (ε * Real.sqrt ε)) :=
            mul_le_mul_of_nonneg_right hcoef_le (by positivity)
        _ = 9 * (Real.sqrt (d : ℝ) * Real.sqrt ε) * (1 + ε) * ε := by ring
        _ = (9 / 14) * (1 + ε) * ε := by rw [hsq_dε]; ring
    have hL : 1 + 1 / (588 * (d : ℝ)) ≤
        (1 + ε) / (1 + (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * VB) := by
      have h588 : 1 / (588 * (d : ℝ)) = ε / 3 := by unfold ε; ring
      rw [h588]
      have hden_pos : 0 < 1 + (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * VB := by positivity
      rw [le_div_iff₀ hden_pos]
      have hmul : (1 + ε / 3) * (1 + (8 * w * Real.sqrt ((d : ℝ) - 1) + 1) * VB) ≤
          (1 + ε / 3) * (1 + (9 / 14) * (1 + ε) * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hpoly : (1 + ε / 3) * (1 + (9 / 14) * (1 + ε) * ε) ≤ 1 + ε := by
        have hε2 : ε ^ 2 ≤ (1 / 100) * ε := by nlinarith
        have hε3 : ε ^ 3 ≤ (1 / 100) * ε ^ 2 := by nlinarith
        nlinarith
      linarith
    have hfrac : (1 : ℝ) / 882 ≤
        (wernerProjThreshold d * (1 + 1 / (588 * (d : ℝ))) - wernerProjThreshold d) /
          (1 - wernerProjThreshold d) := by
      unfold wernerProjThreshold
      have hid : ((1 - 1 / (d : ℝ)) * (1 + 1 / (588 * (d : ℝ))) - (1 - 1 / (d : ℝ))) /
          (1 - (1 - 1 / (d : ℝ))) = (1 - 1 / (d : ℝ)) / 588 := by
        field_simp [hd_pos.ne']; ring
      rw [hid]
      have : (1 : ℝ) / (d : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hd_ge3
      linarith
    have hphysW : wernerProjThreshold d * (1 + 1 / (588 * (d : ℝ))) < 1 := by
      unfold wernerProjThreshold
      have : 1 / (588 * (d : ℝ)) < 1 / (d : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
      have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
      nlinarith
    have hphysI : isoProjThreshold d * (1 + 1 / (588 * (d : ℝ))) < 1 := by
      have hI := isoProjThreshold_le_half' d (by omega)
      have h588 : 1 / (588 * (d : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h1pos : 0 < 1 + 1 / (588 * (d : ℝ)) := by positivity
      have hmul : isoProjThreshold d * (1 + 1 / (588 * (d : ℝ))) ≤
          (1 / 2) * (1 + 1 / (588 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hI h1pos.le
      linarith
    exact ⟨hL, hfrac, hphysW, hphysI⟩
  · -- Part 2: PVM × PVM for all d ≥ 3 (Corollary 5.1)
    intro d hd
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set w : ℝ := 1 - 1 / (d : ℝ)
    set ε : ℝ := 1 / (121 * (d : ℝ))
    set VB : ℝ := condHaarVB d ε
    set T : ℝ := (2 * w) ^ 2 * (25 / 14) * Real.sqrt ((d : ℝ) - 1) * VB
    have hw_pos : 0 < w := by unfold w; rw [sub_pos, div_lt_one hd_pos]; linarith
    have hw_lt1 : w < 1 := by
      unfold w; have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos; linarith
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 363 := by
      unfold ε; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsq_prod : Real.sqrt ((d : ℝ) - 1) * Real.sqrt w * Real.sqrt ε = w / 11 := by
      have h1 : ((d : ℝ) - 1) * w * ε = (w / 11) ^ 2 := by
        unfold w ε; field_simp [hd_pos.ne']; ring
      rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by nlinarith), h1,
        Real.sqrt_sq (by positivity)]
    have hT_eq : T = (50 / 77) * w ^ 3 * (1 + ε) * ε := by
      unfold T VB condHaarVB
      calc
        (2 * w) ^ 2 * (25 / 14) * Real.sqrt ((d : ℝ) - 1) *
            (Real.sqrt w * (1 + ε) * (ε * Real.sqrt ε))
            = (50 / 7) * w ^ 2 * (Real.sqrt ((d : ℝ) - 1) * Real.sqrt w * Real.sqrt ε) *
              (1 + ε) * ε := by ring
        _ = (50 / 7) * w ^ 2 * (w / 11) * (1 + ε) * ε := by rw [hsq_prod]
        _ = (50 / 77) * w ^ 3 * (1 + ε) * ε := by ring
    have hT_lt : T < (66 / 100) * ε := by
      rw [hT_eq]
      have hw3 : w ^ 3 < 1 := pow_lt_one₀ hw_pos.le hw_lt1 (by norm_num)
      have h1 : (50 / 77) * w ^ 3 * (1 + ε) < 66 / 100 := by nlinarith
      exact mul_lt_mul_of_pos_right h1 hε_pos
    have hL : 1 + 1 / (363 * (d : ℝ)) ≤ (1 + ε) / (1 + T) := by
      have h363 : 1 / (363 * (d : ℝ)) = ε / 3 := by unfold ε; ring
      rw [h363]
      have hT_nn : 0 ≤ T := by rw [hT_eq]; positivity
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hphysW : wernerProjThreshold d * (1 + 1 / (363 * (d : ℝ))) < 1 := by
      unfold wernerProjThreshold
      have : 1 / (363 * (d : ℝ)) < 1 / (d : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
      have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
      nlinarith
    have hphysI : isoProjThreshold d * (1 + 1 / (363 * (d : ℝ))) < 1 := by
      have hI := isoProjThreshold_le_half' d (by omega)
      have h363 : 1 / (363 * (d : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have h1pos : 0 < 1 + 1 / (363 * (d : ℝ)) := by positivity
      have hmul : isoProjThreshold d * (1 + 1 / (363 * (d : ℝ))) ≤
          (1 / 2) * (1 + 1 / (363 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hI h1pos.le
      linarith
    exact ⟨hT_lt, hL, hphysW, hphysI⟩
  · -- Part 3: POVM × POVM for all d ≥ 3
    intro d hd
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set δ : ℝ := 1 / (64 * ((d : ℝ) ^ 6))
    set α : ℝ := ((d : ℝ) ^ 2) * δ
    set ε : ℝ := δ / (256 * (d : ℝ))
    set κ : ℝ := (d : ℝ) * α ^ 2 / 16
    set UA : ℝ := Real.sqrt ((d : ℝ) * (1 + α) / δ)
    set VB : ℝ := condHaarVB d ε
    have hδ_pos : 0 < δ := by positivity
    have hα_pos : 0 < α := by positivity
    have hε_pos : 0 < ε := by positivity
    have hκ_eq : κ = ε / 4 := by
      unfold κ α ε δ; field_simp [hd_pos.ne']; ring
    have hα_lt : α < 1 / 1000 := by
      unfold α δ
      have h1 : (d : ℝ) ^ 2 * (1 / (64 * (d : ℝ) ^ 6)) = 1 / (64 * (d : ℝ) ^ 4) := by
        field_simp [hd_pos.ne']
      rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hd4 : (81 : ℝ) ≤ (d : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hd_ge3 4
        norm_num at h; exact h
      linarith
    have hε_lt : ε < 1 / 1000000 := by
      unfold ε δ
      have h1 : 1 / (64 * (d : ℝ) ^ 6) / (256 * (d : ℝ)) = 1 / (16384 * (d : ℝ) ^ 7) := by ring
      rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hd7 : (2187 : ℝ) ≤ (d : ℝ) ^ 7 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hd_ge3 7
        norm_num at h; exact h
      linarith
    have hsqε_lt : Real.sqrt ε < 1 / 1000 := by
      calc Real.sqrt ε < Real.sqrt ((1 / 1000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt hε_pos.le (by norm_num; exact hε_lt)
        _ = 1 / 1000 := Real.sqrt_sq (by norm_num)
    have h8UAVB : (8 * UA + 1) * VB < (51 / 100) * ε := by
      have hw_lt1 : 1 - 1 / (d : ℝ) < 1 := by
        have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos; linarith
      have hsqw : Real.sqrt (1 - 1 / (d : ℝ)) ≤ 1 := by
        calc Real.sqrt (1 - 1 / (d : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hw_lt1.le
        _ = 1 := Real.sqrt_one
      have hUA_sqε : 8 * UA * Real.sqrt ε = (1 / 2) * Real.sqrt (1 + α) := by
        unfold UA
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        have h1 : (d : ℝ) * (1 + α) / δ * ε = (1 / 16 : ℝ) ^ 2 * (1 + α) := by
          unfold ε; field_simp [hd_pos.ne', hδ_pos.ne']; ring
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        ring
      have hsq1α : Real.sqrt (1 + α) < 1001 / 1000 := by
        calc Real.sqrt (1 + α) < Real.sqrt ((1001 / 1000 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by norm_num; linarith)
          _ = 1001 / 1000 := Real.sqrt_sq (by norm_num)
      have hVB_le : VB ≤ (1 + ε) * (ε * Real.sqrt ε) := by
        unfold VB condHaarVB
        calc
          Real.sqrt (1 - 1 / (d : ℝ)) * (1 + ε) * (ε * Real.sqrt ε)
              ≤ 1 * (1 + ε) * (ε * Real.sqrt ε) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hsqw (by positivity)) (by positivity)
          _ = (1 + ε) * (ε * Real.sqrt ε) := by ring
      have h1 : (8 * UA + 1) * VB ≤ (8 * UA * Real.sqrt ε + Real.sqrt ε) * (1 + ε) * ε := by
        calc
          (8 * UA + 1) * VB ≤ (8 * UA + 1) * ((1 + ε) * (ε * Real.sqrt ε)) :=
            mul_le_mul_of_nonneg_left hVB_le (by unfold UA; positivity)
          _ = (8 * UA * Real.sqrt ε + Real.sqrt ε) * (1 + ε) * ε := by ring
      rw [hUA_sqε] at h1
      have hfac : ((1 / 2) * Real.sqrt (1 + α) + Real.sqrt ε) * (1 + ε) < 51 / 100 := by
        nlinarith
      nlinarith
    have hL : 1 + 1 / (81920 * ((d : ℝ) ^ 7)) ≤
        (1 - κ) * (1 + ε) / (1 + (8 * UA + 1) * VB) := by
      have h81920 : 1 / (81920 * ((d : ℝ) ^ 7)) = ε / 5 := by
        unfold ε δ; ring
      rw [h81920, hκ_eq]
      have hden_pos : 0 < 1 + (8 * UA + 1) * VB := by
        unfold UA VB condHaarVB
        have : 0 ≤ 1 - 1 / (d : ℝ) := by
          have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
          linarith
        positivity
      rw [le_div_iff₀ hden_pos]
      nlinarith
    exact ⟨hκ_eq, h8UAVB, hL⟩
  · -- Part 4: d = 3 PVM × POVM > 0.66863
    set w : ℝ := 2 / 3
    set ε : ℝ := 81 / 10000
    set VB : ℝ := condHaarVB 3 ε
    have hrt2 : Real.sqrt 2 < 141422 / 100000 := by
      calc Real.sqrt 2 < Real.sqrt ((141422 / 100000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 141422 / 100000 := Real.sqrt_sq (by norm_num)
    have hrtw : Real.sqrt (1 - 1 / (3 : ℝ)) < 81650 / 100000 := by
      calc Real.sqrt (1 - 1 / (3 : ℝ)) < Real.sqrt ((81650 / 100000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 81650 / 100000 := Real.sqrt_sq (by norm_num)
    have hrtε : Real.sqrt ε = 9 / 100 := by
      unfold ε
      rw [show (81 / 10000 : ℝ) = (9 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hprod : (8 * w * Real.sqrt 2 + 1) * VB < 704 / 100 * (729 / 1000000) := by
      unfold VB condHaarVB
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hrtε]
      have h1 : (8 * w * Real.sqrt 2 + 1) * Real.sqrt (1 - 1 / 3) * (1 + ε) < 704 / 100 := by
        have ha : 8 * w * Real.sqrt 2 + 1 < 8 * (2 / 3) * (141422 / 100000) + 1 := by
          unfold w; linarith
        have hnn1 : 0 ≤ 8 * w * Real.sqrt 2 + 1 := by unfold w; positivity
        have hnn2 : 0 ≤ Real.sqrt (1 - 1 / (3 : ℝ)) := Real.sqrt_nonneg _
        have hmul : (8 * w * Real.sqrt 2 + 1) * Real.sqrt (1 - 1 / 3) <
            (8 * (2 / 3) * (141422 / 100000) + 1) * (81650 / 100000) := by
          nlinarith
        unfold ε
        nlinarith
      have hε3 : ε * (9 / 100) = 729 / 1000000 := by unfold ε; norm_num
      nlinarith
    have hden_pos : 0 < 1 + (8 * w * Real.sqrt 2 + 1) * VB := by
      unfold VB condHaarVB w; positivity
    dsimp only
    rw [mul_div_assoc', lt_div_iff₀ hden_pos]
    unfold ε at *
    nlinarith
  · -- Part 5: d = 3 POVM × POVM > 2/3 + 4.4e-7
    set δ : ℝ := 3 / 10000
    set α : ℝ := 6 * δ
    set ε : ℝ := 4 / 1000000
    set κ : ℝ := 3 * α ^ 2 / 16
    set VB : ℝ := condHaarVB 3 ε
    have h1 : Real.sqrt (3 * (1 + α) / δ - 1) < 101 := by
      calc Real.sqrt (3 * (1 + α) / δ - 1) < Real.sqrt ((101 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by unfold α δ; norm_num) (by unfold α δ; norm_num)
        _ = 101 := Real.sqrt_sq (by norm_num)
    have h2 : Real.sqrt 8 < 3 := by
      calc Real.sqrt 8 < Real.sqrt ((3 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hrtw : Real.sqrt (1 - 1 / (3 : ℝ)) < 8165 / 10000 := by
      calc Real.sqrt (1 - 1 / (3 : ℝ)) < Real.sqrt ((8165 / 10000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 8165 / 10000 := Real.sqrt_sq (by norm_num)
    have hrtε : Real.sqrt ε = 2 / 1000 := by
      unfold ε
      rw [show (4 / 1000000 : ℝ) = (2 / 1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hVB_lt : VB < (817 / 1000) * (8 / 1000000000) := by
      unfold VB condHaarVB
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hrtε]
      unfold ε
      nlinarith
    have hden_pos : 0 < 1 + 417 * VB := by
      unfold VB condHaarVB; positivity
    have h3 : (2 / 3 : ℝ) + 44 / 100000000 < (2 / 3) * ((1 - κ) * (1 + ε) / (1 + 417 * VB)) := by
      rw [mul_div_assoc', lt_div_iff₀ hden_pos]
      unfold κ α δ ε
      nlinarith
    dsimp only
    exact ⟨h1, h2, h3⟩

end WernerSteeringBell
