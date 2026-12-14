-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# Target 2 (Theorem 1.1, `§3.1`, `§3.5`): Topological Interiority and Extrapolation Gain

Proves `t02_topological_interiority_and_asymptotic_gain`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators
open Filter

private lemma bernoulli_one_sub (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - (1 - r) ^ k ≤ (k : ℝ) * r := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : (1 - r) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : r * (1 - r) ^ m ≤ r := by nlinarith
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private lemma isoProjThreshold_le_half (d : ℕ) (hd : 2 ≤ d) :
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

theorem t02_topological_interiority_and_asymptotic_gain :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : Set E) (ρ σ : E) (r₀ t : ℝ),
      Convex ℝ L → 0 < r₀ → 0 < t →
      Metric.ball σ r₀ ⊆ L →
      ((1 + t) • ρ - t • σ) ∈ L →
      Metric.ball ρ (t * r₀ / (1 + t)) ⊆ L ∧ ρ ∈ interior L) ∧
    (∀ (n : ℕ) (r : ℝ), 1 ≤ n → 0 ≤ r → r ≤ 1 →
      1 - (1 - r) ^ (n - 1) ≤ ((n : ℝ) - 1) * r) ∧
    (∀ (m : ℕ) (lamA lamB : ℝ) (Ω : ℝ → ℝ),
      1 ≤ m → 0 < lamA → 0 < lamB →
      (∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Ω r) →
      Asymptotics.IsLittleO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Ω Real.sqrt →
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        let δ := asymptoticDelta Ω ε
        let α := whitenAlpha m δ
        let κ := whitenKappa lamA α
        let UA := aliceBoundUA lamA δ
        let VB := bobBoundVB lamB Ω ε
        0 < δ ∧ α ≤ 1 ∧ κ < 1 ∧ 1 < netExtrapolationGain κ ε UA VB) ∧
    (∀ d : ℕ, 2 ≤ d →
      let τ₀ : ℝ := 1 / (100 * ((d : ℝ) ^ 3))
      let ε : ℝ := τ₀ ^ 6
      let δ : ℝ := τ₀ ^ 4
      let α : ℝ := whitenAlpha d δ
      let κ : ℝ := whitenKappa (1 / (d : ℝ)) α
      let UA : ℝ := aliceBoundUA (1 / (d : ℝ)) δ
      let VB : ℝ := bobBoundVB (1 / (d : ℝ)) (fun r => ((d : ℝ) - 1) * r) ε
      α ≤ 1 ∧ κ < 1 ∧
      1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6) < netExtrapolationGain κ ε UA VB ∧
      wernerProjThreshold d * (1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6)) < 1 ∧
      isoProjThreshold d * (1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6)) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ L ρ σ r₀ t hL hr₀ ht hball hpt
    have hball_rho : Metric.ball ρ (t * r₀ / (1 + t)) ⊆ L := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      set y : E := σ + ((1 + t) / t) • (x - ρ) with hy_def
      have hy_ball : y ∈ Metric.ball σ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hy_def, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have h1t : 0 < 1 + t := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ ht]
        have hx' := (lt_div_iff₀ h1t).mp hx
        linarith
      have hy_mem : y ∈ L := hball hy_ball
      have hconv := hL hpt hy_mem (a := 1 / (1 + t)) (b := t / (1 + t))
        (by positivity) (by positivity) (by field_simp [show (1 + t) ≠ 0 by linarith])
      have hcomb : (1 / (1 + t)) • ((1 + t) • ρ - t • σ) + (t / (1 + t)) • y = x := by
        rw [hy_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
        have h1t : (1 + t) ≠ 0 := by linarith
        have ht0 : t ≠ 0 := ht.ne'
        have c1 : 1 / (1 + t) * (1 + t) = 1 := by field_simp [h1t]
        have c2 : 1 / (1 + t) * t = t / (1 + t) := by ring
        have c3 : t / (1 + t) * ((1 + t) / t) = 1 := by field_simp [h1t, ht0]
        rw [c1, c2, c3, one_smul, one_smul]
        abel
      rw [hcomb] at hconv
      exact hconv
    exact ⟨hball_rho, mem_interior.mpr
      ⟨Metric.ball ρ (t * r₀ / (1 + t)), hball_rho, Metric.isOpen_ball,
        Metric.mem_ball_self (by positivity)⟩⟩
  · intro n r hn hr0 hr1
    have h := bernoulli_one_sub (n - 1) r hr0 hr1
    rw [Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  · intro m lamA lamB Ω hm hlamA hlamB hΩ_pos hΩ_o
    have hratio : Tendsto (fun ε : ℝ => Ω ε / Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := hΩ_o.tendsto_div_nhds_zero
    have hε_small : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < 1 / 2 := by
      have hlt : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 / 2 :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hε2
      exact ⟨hε, hε2⟩
    have hC1 : (0 : ℝ) < min (1 / (((m : ℝ) ^ 4) + 1)) (4 * lamA / (((m : ℝ) ^ 4) + 1)) := by
      positivity
    have hC2 : (0 : ℝ) < (1 / (4 * (1 + 2 / lamB))) ^ 2 := by positivity
    have hC3 : (0 : ℝ) < (1 / (32 * (1 + 2 / lamB))) ^ 4 * (lamA / 2) ^ 2 := by positivity
    have hR1 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Ω ε / Real.sqrt ε < min (1 / (((m : ℝ) ^ 4) + 1)) (4 * lamA / (((m : ℝ) ^ 4) + 1)) :=
      hratio.eventually (gt_mem_nhds hC1)
    have hR2 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Ω ε < (1 / (4 * (1 + 2 / lamB))) ^ 2 := by
      have hΩ_zero : Tendsto Ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsqrt0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa [Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        have hmul := hratio.mul hsqrt0
        simp only [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp [hs]
      exact hΩ_zero.eventually (gt_mem_nhds hC2)
    have hR3 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Ω ε / Real.sqrt ε < (1 / (32 * (1 + 2 / lamB))) ^ 4 * (lamA / 2) ^ 2 :=
      hratio.eventually (gt_mem_nhds hC3)
    filter_upwards [hε_small, hΩ_pos, hR1, hR2, hR3] with ε ⟨hε0, hε2⟩ hΩp hr1 hr2 hr3
    set δ := asymptoticDelta Ω ε
    set α := whitenAlpha m δ
    set κ := whitenKappa lamA α
    set UA := aliceBoundUA lamA δ
    set VB := bobBoundVB lamB Ω ε
    have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos hΩp hsqε)
    have hδ_sq : δ ^ 2 = Ω ε * Real.sqrt ε := Real.sq_sqrt (mul_pos hΩp hsqε).le
    have hδ_sq_div : δ ^ 2 / ε = Ω ε / Real.sqrt ε := by
      calc
        δ ^ 2 / ε = (Ω ε * Real.sqrt ε) / (Real.sqrt ε * Real.sqrt ε) := by
          rw [hδ_sq, Real.mul_self_sqrt hε0.le]
        _ = Ω ε / Real.sqrt ε := by field_simp [hsqε.ne']
    have hα_le : α ≤ 1 := by
      have h1 : Ω ε / Real.sqrt ε < 1 / (((m : ℝ) ^ 4) + 1) := lt_of_lt_of_le hr1 (min_le_left _ _)
      have hαsq : α ^ 2 ≤ 1 := by
        have hm4 : 0 ≤ (m : ℝ) ^ 4 := by positivity
        have hα2 : α ^ 2 = ((m : ℝ) ^ 4) * (δ ^ 2) := by
          unfold α whitenAlpha; ring
        have hδ2_le : δ ^ 2 < (1 / (((m : ℝ) ^ 4) + 1)) * ε := by
          rw [← hδ_sq_div] at h1
          exact (div_lt_iff₀ hε0).mp h1
        have hε_le1 : ε ≤ 1 := by linarith
        have hfrac : ((m : ℝ) ^ 4) * (1 / (((m : ℝ) ^ 4) + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
        calc
          α ^ 2 = ((m : ℝ) ^ 4) * (δ ^ 2) := hα2
          _ ≤ ((m : ℝ) ^ 4) * ((1 / (((m : ℝ) ^ 4) + 1)) * ε) := by
            exact mul_le_mul_of_nonneg_left hδ2_le.le hm4
          _ = (((m : ℝ) ^ 4) * (1 / (((m : ℝ) ^ 4) + 1))) * ε := by ring
          _ ≤ 1 * 1 := mul_le_mul hfrac hε_le1 hε0.le (by norm_num)
          _ = 1 := mul_one 1
      nlinarith [show 0 ≤ α from by unfold α whitenAlpha; positivity]
    have hκ_le : κ ≤ ε / 4 := by
      have h1 : Ω ε / Real.sqrt ε < 4 * lamA / (((m : ℝ) ^ 4) + 1) :=
        lt_of_lt_of_le hr1 (min_le_right _ _)
      rw [← hδ_sq_div] at h1
      have hδ2_le : δ ^ 2 < (4 * lamA / (((m : ℝ) ^ 4) + 1)) * ε := (div_lt_iff₀ hε0).mp h1
      have hκ_eq : κ = ((m : ℝ) ^ 4) * δ ^ 2 / (16 * lamA) := by
        unfold κ whitenKappa α whitenAlpha; ring
      rw [hκ_eq, div_le_iff₀ (by positivity)]
      have hbound : ((m : ℝ) ^ 4) * δ ^ 2 ≤ 4 * lamA * ε := by
        have hm4 : 0 ≤ (m : ℝ) ^ 4 := by positivity
        have hfrac : ((m : ℝ) ^ 4) * (4 * lamA / (((m : ℝ) ^ 4) + 1)) ≤ 4 * lamA := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        calc
          ((m : ℝ) ^ 4) * δ ^ 2 ≤ ((m : ℝ) ^ 4) * ((4 * lamA / (((m : ℝ) ^ 4) + 1)) * ε) :=
            mul_le_mul_of_nonneg_left hδ2_le.le hm4
          _ = (((m : ℝ) ^ 4) * (4 * lamA / (((m : ℝ) ^ 4) + 1))) * ε := by ring
          _ ≤ (4 * lamA) * ε := mul_le_mul_of_nonneg_right hfrac hε0.le
      linarith
    have hκ_lt : κ < 1 := by linarith
    have hVB_le : VB ≤ ε / 4 := by
      have hsq : Real.sqrt (Ω ε) ≤ 1 / (4 * (1 + 2 / lamB)) := by
        calc
          Real.sqrt (Ω ε) ≤ Real.sqrt ((1 / (4 * (1 + 2 / lamB))) ^ 2) :=
            Real.sqrt_le_sqrt hr2.le
          _ = 1 / (4 * (1 + 2 / lamB)) := Real.sqrt_sq (by positivity)
      unfold VB bobBoundVB
      have hfac : 0 < 1 + 2 / lamB := by positivity
      calc
        (1 + 2 / lamB) * ε * Real.sqrt (Ω ε)
            ≤ (1 + 2 / lamB) * ε * (1 / (4 * (1 + 2 / lamB))) := by
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ε / 4 := by field_simp [hfac.ne']
    have hUAVB_le : 8 * UA * VB ≤ ε / 4 := by
      have hLHS_nn : 0 ≤ 8 * UA * VB := by
        unfold UA aliceBoundUA VB bobBoundVB; positivity
      have hsq_bound : (8 * UA * VB) ^ 2 ≤ (ε / 4) ^ 2 := by
        have hUA_sq : UA ^ 2 = 2 / (lamA * δ) := by
          unfold UA aliceBoundUA
          exact Real.sq_sqrt (by positivity)
        have hVB_sq : VB ^ 2 = (1 + 2 / lamB) ^ 2 * ε ^ 2 * Ω ε := by
          unfold VB bobBoundVB
          rw [mul_pow, mul_pow, Real.sq_sqrt hΩp.le]
        have hprod_sq : (8 * UA * VB) ^ 2 =
            64 * (1 + 2 / lamB) ^ 2 * (2 / lamA) * ε ^ 2 * (Ω ε / δ) := by
          calc
            (8 * UA * VB) ^ 2 = 64 * UA ^ 2 * VB ^ 2 := by ring
            _ = 64 * (2 / (lamA * δ)) * ((1 + 2 / lamB) ^ 2 * ε ^ 2 * Ω ε) := by
              rw [hUA_sq, hVB_sq]
            _ = 64 * (1 + 2 / lamB) ^ 2 * (2 / lamA) * ε ^ 2 * (Ω ε / δ) := by
              field_simp [hlamA.ne', hδ_pos.ne']
        have hΩ_div_δ : Ω ε / δ = Real.sqrt (Ω ε / Real.sqrt ε) := by
          have hsq1 : (Ω ε / δ) ^ 2 = Ω ε / Real.sqrt ε := by
            rw [div_pow, hδ_sq]
            field_simp [hΩp.ne', hsqε.ne']
          rw [← hsq1, Real.sqrt_sq (by positivity)]
        have hsqrt_le : Real.sqrt (Ω ε / Real.sqrt ε) ≤
            (1 / (32 * (1 + 2 / lamB))) ^ 2 * (lamA / 2) := by
          calc
            Real.sqrt (Ω ε / Real.sqrt ε)
                ≤ Real.sqrt (((1 / (32 * (1 + 2 / lamB))) ^ 2 * (lamA / 2)) ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  have : ((1 / (32 * (1 + 2 / lamB))) ^ 2 * (lamA / 2)) ^ 2 =
                      (1 / (32 * (1 + 2 / lamB))) ^ 4 * (lamA / 2) ^ 2 := by ring
                  rw [this]; exact hr3.le
            _ = (1 / (32 * (1 + 2 / lamB))) ^ 2 * (lamA / 2) := Real.sqrt_sq (by positivity)
        rw [hprod_sq, hΩ_div_δ]
        have hfac : 0 < 1 + 2 / lamB := by positivity
        calc
          64 * (1 + 2 / lamB) ^ 2 * (2 / lamA) * ε ^ 2 * Real.sqrt (Ω ε / Real.sqrt ε)
              ≤ 64 * (1 + 2 / lamB) ^ 2 * (2 / lamA) * ε ^ 2 *
                ((1 / (32 * (1 + 2 / lamB))) ^ 2 * (lamA / 2)) := by
                exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = (ε / 4) ^ 2 := by field_simp [hlamA.ne', hfac.ne']; ring
      nlinarith
    refine ⟨hδ_pos, hα_le, hκ_lt, ?_⟩
    unfold netExtrapolationGain
    have hden_pos : 0 < 1 + 8 * UA * VB + VB := by
      have : 0 ≤ 8 * UA * VB := by unfold UA aliceBoundUA VB bobBoundVB; positivity
      have : 0 ≤ VB := by unfold VB bobBoundVB; positivity
      linarith
    rw [lt_div_iff₀ hden_pos, one_mul]
    nlinarith
  · intro d hd
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set τ₀ : ℝ := 1 / (100 * ((d : ℝ) ^ 3))
    set ε : ℝ := τ₀ ^ 6
    set δ : ℝ := τ₀ ^ 4
    set α : ℝ := whitenAlpha d δ
    set κ : ℝ := whitenKappa (1 / (d : ℝ)) α
    set UA : ℝ := aliceBoundUA (1 / (d : ℝ)) δ
    set VB : ℝ := bobBoundVB (1 / (d : ℝ)) (fun r => ((d : ℝ) - 1) * r) ε
    have hτ₀_pos : 0 < τ₀ := by positivity
    have hε_pos : 0 < ε := by positivity
    have hδ_pos : 0 < δ := by positivity
    have hd2τ : (d : ℝ) ^ 2 * τ₀ ≤ 1 / 200 := by
      have : (d : ℝ) ^ 2 * τ₀ = 1 / (100 * (d : ℝ)) := by
        unfold τ₀; field_simp [hd_pos.ne']
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hτ₀_le : τ₀ ≤ 1 / 800 := by
      unfold τ₀
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((d : ℝ) - 2)]
    have hα_le : α ≤ 1 := by
      have hα_eq : α = ((d : ℝ) ^ 2 * τ₀) * τ₀ ^ 3 := by
        unfold α whitenAlpha δ; ring
      have hτ3 : τ₀ ^ 3 ≤ 1 := pow_le_one₀ (n := 3) hτ₀_pos.le (by linarith)
      rw [hα_eq]
      nlinarith
    have hκ_le : κ ≤ (1 / 20000 : ℝ) * ε := by
      have hκ_eq : κ = ((d : ℝ) ^ 5 * τ₀ ^ 2 / 16) * ε := by
        unfold κ whitenKappa α whitenAlpha δ ε; field_simp [hd_pos.ne']
      have hd5 : (d : ℝ) ^ 5 * τ₀ ^ 2 ≤ 1 / 20000 := by
        have h : (d : ℝ) ^ 5 * τ₀ ^ 2 = 1 / (10000 * (d : ℝ)) := by
          unfold τ₀; field_simp [hd_pos.ne']; norm_num
        rw [h, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [hκ_eq]
      nlinarith
    have hκ_lt : κ < 1 := by
      have hε_lt1 : ε < 1 := pow_lt_one₀ hτ₀_pos.le (by linarith) (by norm_num)
      linarith
    have hUA_eq : UA = Real.sqrt (2 * (d : ℝ)) / τ₀ ^ 2 := by
      unfold UA aliceBoundUA δ
      have : 2 / (1 / (d : ℝ) * τ₀ ^ 4) = (2 * (d : ℝ)) / (τ₀ ^ 2) ^ 2 := by
        field_simp [hd_pos.ne', hτ₀_pos.ne']
      rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hVB_le : VB ≤ 3 * (d : ℝ) * Real.sqrt (d : ℝ) * τ₀ ^ 9 := by
      unfold VB bobBoundVB ε
      have h1 : 1 + 2 / (1 / (d : ℝ)) ≤ 3 * (d : ℝ) := by
        have : 2 / (1 / (d : ℝ)) = 2 * (d : ℝ) := by field_simp [hd_pos.ne']
        linarith
      have h2 : Real.sqrt (((d : ℝ) - 1) * τ₀ ^ 6) ≤ Real.sqrt (d : ℝ) * τ₀ ^ 3 := by
        have hsub : ((d : ℝ) - 1) * τ₀ ^ 6 ≤ (d : ℝ) * (τ₀ ^ 3) ^ 2 := by
          have : (τ₀ ^ 3) ^ 2 = τ₀ ^ 6 := by ring
          rw [this]; nlinarith
        calc
          Real.sqrt (((d : ℝ) - 1) * τ₀ ^ 6)
              ≤ Real.sqrt ((d : ℝ) * (τ₀ ^ 3) ^ 2) := Real.sqrt_le_sqrt hsub
          _ = Real.sqrt (d : ℝ) * τ₀ ^ 3 := by
            rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq (by positivity)]
      calc
        (1 + 2 / (1 / (d : ℝ))) * τ₀ ^ 6 * Real.sqrt (((d : ℝ) - 1) * τ₀ ^ 6)
            ≤ (3 * (d : ℝ)) * τ₀ ^ 6 * (Real.sqrt (d : ℝ) * τ₀ ^ 3) := by
              refine mul_le_mul ?_ h2 (Real.sqrt_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3 * (d : ℝ) * Real.sqrt (d : ℝ) * τ₀ ^ 9 := by ring
    have hcost_le : 8 * UA * VB + VB ≤ (185 / 1000 : ℝ) * ε := by
      have h8UAVB : 8 * UA * VB ≤ 34 * ((d : ℝ) ^ 2 * τ₀) * ε := by
        have hprod : 8 * UA * VB ≤ 24 * Real.sqrt 2 * (d : ℝ) ^ 2 * τ₀ ^ 7 := by
          have h1 : 8 * UA * VB ≤ 8 * (Real.sqrt (2 * (d : ℝ)) / τ₀ ^ 2) *
              (3 * (d : ℝ) * Real.sqrt (d : ℝ) * τ₀ ^ 9) := by
            rw [hUA_eq]
            exact mul_le_mul_of_nonneg_left hVB_le (by positivity)
          have hsq : Real.sqrt (2 * (d : ℝ)) * Real.sqrt (d : ℝ) = Real.sqrt 2 * (d : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt hd_pos.le]
          calc
            8 * UA * VB
                ≤ 8 * (Real.sqrt (2 * (d : ℝ)) / τ₀ ^ 2) *
                  (3 * (d : ℝ) * Real.sqrt (d : ℝ) * τ₀ ^ 9) := h1
            _ = 24 * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt (d : ℝ)) * (d : ℝ) * τ₀ ^ 7 := by
              field_simp [hτ₀_pos.ne']; ring
            _ = 24 * Real.sqrt 2 * (d : ℝ) ^ 2 * τ₀ ^ 7 := by rw [hsq]; ring
        have hrt2 : 24 * Real.sqrt 2 ≤ 34 := by
          have h2 : (24 * Real.sqrt 2) ^ 2 ≤ 34 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have hτ7 : (d : ℝ) ^ 2 * τ₀ ^ 7 = ((d : ℝ) ^ 2 * τ₀) * ε := by unfold ε; ring
        calc
          8 * UA * VB ≤ 24 * Real.sqrt 2 * ((d : ℝ) ^ 2 * τ₀ ^ 7) := by linarith
          _ ≤ 34 * ((d : ℝ) ^ 2 * τ₀ ^ 7) := by
            exact mul_le_mul_of_nonneg_right hrt2 (by positivity)
          _ = 34 * ((d : ℝ) ^ 2 * τ₀) * ε := by rw [hτ7]; ring
      have hVB_tiny : VB ≤ 3 * ((d : ℝ) ^ 2 * τ₀) * ε := by
        have hsqd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          simpa [Real.sqrt_sq hd_pos.le] using this
        have hτ9 : τ₀ ^ 9 ≤ τ₀ * ε := by
          have : τ₀ ^ 9 = τ₀ ^ 2 * (τ₀ * ε) := by unfold ε; ring
          rw [this]
          have : τ₀ ^ 2 ≤ 1 := by nlinarith
          nlinarith [show 0 ≤ τ₀ * ε from by positivity]
        calc
          VB ≤ 3 * (d : ℝ) * Real.sqrt (d : ℝ) * τ₀ ^ 9 := hVB_le
          _ ≤ 3 * (d : ℝ) * (d : ℝ) * (τ₀ * ε) := by
            refine mul_le_mul ?_ hτ9 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hsqd (by positivity)
          _ = 3 * ((d : ℝ) ^ 2 * τ₀) * ε := by ring
      have h37 : (34 + 3) * ((d : ℝ) ^ 2 * τ₀) ≤ 185 / 1000 := by linarith
      nlinarith
    have hε_eq : 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6) = ε / 2 := by
      unfold ε τ₀; rw [one_div_pow]; ring
    have hε_small : ε ≤ 1 / 1000 := by
      have h2 : τ₀ ^ 2 ≤ (1 / 800 : ℝ) ^ 2 := pow_le_pow_left₀ hτ₀_pos.le hτ₀_le 2
      have h2' : τ₀ ^ 2 ≤ 1 / 1000 := by linarith [show (1 / 800 : ℝ) ^ 2 ≤ 1 / 1000 by norm_num]
      have h4 : τ₀ ^ 4 ≤ 1 := pow_le_one₀ (n := 4) hτ₀_pos.le (by linarith)
      have h6 : ε = τ₀ ^ 4 * τ₀ ^ 2 := by unfold ε; ring
      nlinarith
    have hgain : 1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6) < netExtrapolationGain κ ε UA VB := by
      rw [hε_eq]
      unfold netExtrapolationGain
      have hden_pos : 0 < 1 + 8 * UA * VB + VB := by
        have : 0 ≤ 8 * UA * VB := by unfold UA aliceBoundUA VB bobBoundVB; positivity
        have : 0 ≤ VB := by unfold VB bobBoundVB; positivity
        linarith
      rw [lt_div_iff₀ hden_pos]
      have hmul : (1 + ε / 2) * (1 + 8 * UA * VB + VB) ≤ (1 + ε / 2) * (1 + (185 / 1000) * ε) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcost_le]) (by positivity)
      have hL : (1 - (1 / 20000 : ℝ) * ε) * (1 + ε) ≤ (1 - κ) * (1 + ε) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ_le]) (by positivity)
      have hdiff : (1 - (1 / 20000 : ℝ) * ε) * (1 + ε) - (1 + ε / 2) * (1 + (185 / 1000) * ε) =
          ε * (31495 / 100000 - (9255 / 100000) * ε) := by ring
      have hpos : 0 < ε * (31495 / 100000 - (9255 / 100000) * ε) :=
        mul_pos hε_pos (by linarith only [hε_small])
      linarith only [hmul, hL, hdiff, hpos]
    have hphys_W : wernerProjThreshold d * (1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6)) < 1 := by
      rw [hε_eq]
      unfold wernerProjThreshold
      have hεd : ε / 2 < 1 / (d : ℝ) := by
        have h1 : τ₀ ^ 5 < 1 := pow_lt_one₀ hτ₀_pos.le (by linarith only [hτ₀_le]) (by norm_num)
        have h2 : ε = τ₀ ^ 5 * τ₀ := by unfold ε; ring
        have h3 : τ₀ ≤ 1 / (100 * (d : ℝ)) := by
          unfold τ₀
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge2]
          have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith only [hd2, hd_pos]
          linarith only [hd3]
        have h4 : 1 / (100 * (d : ℝ)) < 1 / (d : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith only [hd_pos]
        have h5 : ε < τ₀ := by nlinarith only [h1, h2, hτ₀_pos]
        linarith only [h5, h3, h4, hε_pos]
      have h1d : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
      nlinarith only [hεd, h1d, hε_pos]
    have hphys_I : isoProjThreshold d * (1 + 1 / (2 * (100 * ((d : ℝ) ^ 3)) ^ 6)) < 1 := by
      rw [hε_eq]
      have hI := isoProjThreshold_le_half d hd
      have h1pos : 0 < 1 + ε / 2 := by positivity
      have hmul : isoProjThreshold d * (1 + ε / 2) ≤ (1 / 2) * (1 + ε / 2) :=
        mul_le_mul_of_nonneg_right hI h1pos.le
      linarith only [hmul, hε_small]
    exact ⟨hα_le, hκ_lt, hgain, hphys_W, hphys_I⟩

end WernerSteeringBell
