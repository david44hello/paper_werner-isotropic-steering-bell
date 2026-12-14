-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Tactic

/-!
# Target 3 (Lemma 3.1, `§3.3`, `§4.3`): Whitening Spectral Contraction and Dual Support Bound

Proves `t03_whitening_spectral_and_dual_bound`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators Matrix ComplexOrder

private lemma hermitian_trace_im_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) : A.trace.im = 0 := by
  have hconj : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  have him : -A.trace.im = A.trace.im := by
    have := congrArg Complex.im hconj
    simpa [Complex.conj_im] using this
  linarith

private lemma hermitian_mul_trace_im_eq_zero {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : -(A * B).trace.im = (A * B).trace.im := by
    have := congrArg Complex.im hconj
    simpa [Complex.conj_im] using this
  linarith

theorem t03_whitening_spectral_and_dual_bound :
    (∀ α lam : ℝ, 0 < α → α ≤ 1 → 1 ≤ lam → lam ≤ 1 + α →
      |1 - 2 * Real.sqrt lam / (1 + Real.sqrt (1 + α))| ≤
        (Real.sqrt (1 + α) - 1) / (Real.sqrt (1 + α) + 1) ∧
      (Real.sqrt (1 + α) - 1) / (Real.sqrt (1 + α) + 1) ≤ α / 4) ∧
    (∀ {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) (z w : Fin m → ℂ) (c : ℝ),
      S.IsHermitian → S.mulVec w = 0 →
      dotProduct (star z) (S.mulVec z) =
        dotProduct (star (z - (c : ℂ) • w)) (S.mulVec (z - (c : ℂ) • w))) ∧
    (∀ {m : ℕ} {ι : Type*} [Fintype ι]
      (H G S : ι → Matrix (Fin m) (Fin m) ℂ) (Y ρA : Matrix (Fin m) (Fin m) ℂ)
      (α lamA : ℝ),
      0 < α → 0 < lamA → whitenKappa lamA α < 1 →
      ρA.trace = 1 →
      (∑ i, G i) = 1 →
      (∑ i, (ρA * G i).trace) = 1 →
      (∀ i, S i = Y - (((1 - whitenKappa lamA α) : ℂ) • H i) -
        (((whitenKappa lamA α : ℂ) * (H i).trace) • ρA)) →
      (∀ i, (S i).IsHermitian ∧ (G i).IsHermitian ∧ (H i).IsHermitian) →
      Y.IsHermitian → ρA.IsHermitian →
      (∀ i, 0 ≤ (S i).trace.re ∧ 0 ≤ (G i).trace.re ∧
        lamA * (G i).trace.re ≤ (ρA * G i).trace.re ∧
        (S i * G i).trace.re ≤ (α / 4) ^ 2 * (S i).trace.re * (G i).trace.re) →
      Y.trace.re ≤ ∑ i, (H i * G i).trace.re) ∧
    (∀ w : Fin 9 → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∑ i, w i) = 3 →
      let δ : ℝ := 3 / 10000
      3 ≤ (Finset.univ.filter (fun i : Fin 9 => δ ≤ w i)).card ∧
      (∑ i : Fin 9, (max (w i) δ - w i)) ≤ 6 * δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α lam hα0 _hα1 hlam1 hlam2
    set s : ℝ := Real.sqrt (1 + α)
    set t : ℝ := Real.sqrt lam
    have hs1 : 1 ≤ s := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have ht1 : 1 ≤ t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
    have hts : t ≤ s := Real.sqrt_le_sqrt hlam2
    have h1s : 0 < 1 + s := by linarith
    constructor
    · rw [abs_le]
      constructor
      · have : -((s - 1) / (s + 1)) = 1 - 2 * s / (1 + s) := by
          field_simp [h1s.ne', show s + 1 ≠ 0 by linarith]; ring
        rw [this]
        have : 2 * t / (1 + s) ≤ 2 * s / (1 + s) :=
          div_le_div_of_nonneg_right (by linarith) h1s.le
        linarith
      · have : (s - 1) / (s + 1) = 1 - 2 * 1 / (1 + s) := by
          field_simp [h1s.ne', show s + 1 ≠ 0 by linarith]; ring
        rw [this]
        have : 2 * 1 / (1 + s) ≤ 2 * t / (1 + s) :=
          div_le_div_of_nonneg_right (by linarith) h1s.le
        linarith
    · have hs_sq : s ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
      have hident : (s - 1) / (s + 1) = α / (s + 1) ^ 2 := by
        field_simp [show s + 1 ≠ 0 by linarith]
        nlinarith [hs_sq]
      rw [hident]
      exact div_le_div_of_nonneg_left hα0.le (by norm_num) (by nlinarith)
  · intro m S z w c hS hSw
    have hmul : S.mulVec (z - (c : ℂ) • w) = S.mulVec z := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hSw, smul_zero, sub_zero]
    rw [hmul, star_sub, sub_dotProduct, star_smul, smul_dotProduct]
    have hzero : dotProduct (star w) (S.mulVec z) = 0 := by
      have h1 : dotProduct (star w) (S.mulVec z) = dotProduct (star (Sᴴ.mulVec w)) z := by
        simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
          mul_comm, mul_left_comm, mul_assoc]
        rw [Finset.sum_comm]
      rw [h1, hS.eq, hSw, star_zero, zero_dotProduct]
    rw [hzero, smul_zero, sub_zero]
  · intro m ι _ H G S Y ρA α lamA hα hlamA hκ_lt hρ_tr hG_sum hρG_sum hS_def hHerm hY hρ hbounds
    set κ : ℝ := whitenKappa lamA α
    have htr_H : ∀ i, (H i).trace = Y.trace - (S i).trace := by
      intro i
      have h1 := congrArg Matrix.trace (hS_def i)
      simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hρ_tr, mul_one] at h1
      have : (S i).trace = Y.trace - (H i).trace := by
        rw [h1]; ring
      linear_combination this
    have hsum_SG :
        ∑ i, (S i * G i).trace =
          Y.trace - ((1 - κ : ℂ) * ∑ i, (H i * G i).trace) -
            (κ : ℂ) * ∑ i, (H i).trace * (ρA * G i).trace := by
      have hterm : ∀ i, (S i * G i).trace =
          (Y * G i).trace - (1 - (κ : ℂ)) * (H i * G i).trace -
            (κ : ℂ) * ((H i).trace * (ρA * G i).trace) := by
        intro i
        rw [hS_def i, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hYG : ∑ i, (Y * G i).trace = Y.trace := by
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, hG_sum, Matrix.mul_one]
      rw [hYG]
    have hsum_HρG :
        ∑ i, (H i).trace * (ρA * G i).trace =
          Y.trace - ∑ i, (S i).trace * (ρA * G i).trace := by
      have h1 : ∀ i, (H i).trace * (ρA * G i).trace =
          Y.trace * (ρA * G i).trace - (S i).trace * (ρA * G i).trace := by
        intro i; rw [htr_H i]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hρG_sum, mul_one]
    have hcomplex_id :
        ((1 - κ : ℝ) : ℂ) * ((∑ i, (H i * G i).trace) - Y.trace) =
          ∑ i, ((κ : ℂ) * (S i).trace * (ρA * G i).trace - (S i * G i).trace) := by
      have hrhs : ∑ i, ((κ : ℂ) * (S i).trace * (ρA * G i).trace - (S i * G i).trace) =
          (κ : ℂ) * (∑ i, (S i).trace * (ρA * G i).trace) - ∑ i, (S i * G i).trace := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hrhs, hsum_SG, hsum_HρG]
      push_cast; ring
    have hreal_id :
        (1 - κ) * ((∑ i, (H i * G i).trace.re) - Y.trace.re) =
          ∑ i, (κ * (S i).trace.re * (ρA * G i).trace.re - (S i * G i).trace.re) := by
      have hre := congrArg Complex.re hcomplex_id
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hSim : (S i).trace.im = 0 := hermitian_trace_im_eq_zero (hHerm i).1
      have hρGim : (ρA * G i).trace.im = 0 := hermitian_mul_trace_im_eq_zero hρ (hHerm i).2.1
      simp [hSim, hρGim]
    have hnonneg : 0 ≤ ∑ i, (κ * (S i).trace.re * (ρA * G i).trace.re - (S i * G i).trace.re) := by
      refine Finset.sum_nonneg ?_
      intro i _
      obtain ⟨hS_nn, hG_nn, hρG_lb, hSG_ub⟩ := hbounds i
      have hκ_mul : κ * lamA = (α / 4) ^ 2 := by
        unfold κ whitenKappa; field_simp [hlamA.ne']; ring
      have h1 : (α / 4) ^ 2 * (S i).trace.re * (G i).trace.re ≤
          κ * (S i).trace.re * (ρA * G i).trace.re := by
        have hκ_nn : 0 ≤ κ := by unfold κ whitenKappa; positivity
        calc
          (α / 4) ^ 2 * (S i).trace.re * (G i).trace.re
              = κ * (S i).trace.re * (lamA * (G i).trace.re) := by
                rw [← hκ_mul]; ring
          _ ≤ κ * (S i).trace.re * (ρA * G i).trace.re := by
            exact mul_le_mul_of_nonneg_left hρG_lb (mul_nonneg hκ_nn hS_nn)
      linarith
    have h1κ : 0 < 1 - κ := by linarith
    nlinarith
  · intro w hw hsum
    set δ : ℝ := 3 / 10000
    set A : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => δ ≤ w i)
    set B : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => ¬ δ ≤ w i)
    have hpart : A.card + B.card = 9 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 9)))
        (p := fun i : Fin 9 => δ ≤ w i) (f := fun _ => (1 : ℕ))
      simpa [A, B] using h
    have hsum_split : (∑ i ∈ A, w i) + (∑ i ∈ B, w i) = 3 := by
      rw [← hsum]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 9 => δ ≤ w i) w
    have hA_ge3 : 3 ≤ A.card := by
      by_contra hlt
      have hA_le2 : A.card ≤ 2 := by omega
      have hB_le9 : B.card ≤ 9 := by omega
      have hA_sum : ∑ i ∈ A, w i ≤ (A.card : ℝ) := by
        calc
          ∑ i ∈ A, w i ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hw i).2)
          _ = (A.card : ℝ) := by simp
      have hB_sum : ∑ i ∈ B, w i ≤ (B.card : ℝ) * δ := by
        calc
          ∑ i ∈ B, w i ≤ ∑ _i ∈ B, δ := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have : ¬ δ ≤ w i := (Finset.mem_filter.mp hi).2
            linarith
          _ = (B.card : ℝ) * δ := by simp
      have hA_cast : (A.card : ℝ) ≤ 2 := by exact_mod_cast hA_le2
      have hB_cast : (B.card : ℝ) ≤ 9 := by exact_mod_cast hB_le9
      have hδ_val : δ = 3 / 10000 := rfl
      have hB_mul : (B.card : ℝ) * δ ≤ 9 * (3 / 10000) := by
        calc (B.card : ℝ) * δ ≤ 9 * δ := mul_le_mul_of_nonneg_right hB_cast (by rw [hδ_val]; norm_num)
        _ = 9 * (3 / 10000) := by rw [hδ_val]
      have htot : (∑ i ∈ A, w i) + (∑ i ∈ B, w i) < 3 := by
        calc (∑ i ∈ A, w i) + (∑ i ∈ B, w i)
            ≤ (A.card : ℝ) + (B.card : ℝ) * δ := add_le_add hA_sum hB_sum
          _ ≤ 2 + 9 * (3 / 10000) := add_le_add hA_cast hB_mul
          _ < 3 := by norm_num
      exact lt_irrefl 3 (hsum_split ▸ htot)
    have hB_le6 : B.card ≤ 6 := by omega
    have hmax_sum : ∑ i : Fin 9, (max (w i) δ - w i) ≤ 6 * δ := by
      have hsp := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 9)))
        (p := fun i : Fin 9 => δ ≤ w i) (f := fun i => max (w i) δ - w i)).symm
      rw [hsp]
      have hA_zero : ∑ i ∈ A, (max (w i) δ - w i) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hle : δ ≤ w i := (Finset.mem_filter.mp hi).2
        rw [max_eq_left hle, sub_self]
      have hB_bound : ∑ i ∈ B, (max (w i) δ - w i) ≤ (B.card : ℝ) * δ := by
        calc
          ∑ i ∈ B, (max (w i) δ - w i)
              ≤ ∑ _i ∈ B, δ := by
                refine Finset.sum_le_sum ?_
                intro i hi
                have hlt : w i < δ := not_le.mp (Finset.mem_filter.mp hi).2
                rw [max_eq_right hlt.le]
                linarith [(hw i).1]
          _ = (B.card : ℝ) * δ := by simp
      have hB_cast : (B.card : ℝ) ≤ 6 := by exact_mod_cast hB_le6
      have hδ_pos : 0 ≤ δ := by unfold δ; norm_num
      change (∑ i ∈ A, (max (w i) δ - w i)) + (∑ i ∈ B, (max (w i) δ - w i)) ≤ 6 * δ
      nlinarith
    exact ⟨hA_ge3, hmax_sum⟩

end WernerSteeringBell
