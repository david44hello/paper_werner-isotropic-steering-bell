-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of T08 — Two-Qutrit Residual Cancellation and Analytic Visibility Bound
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

theorem t08_qutrit_analytic_cancellation_visibility :
    (∀ X : Fin 3 → ℝ, (∀ i, |X i| ≤ 1) →
      let Xbar := (∑ i : Fin 3, X i) / 3
      (∀ i, |X i - Xbar| ≤ 4 / 3 ∧
        0 ≤ (1 + (3 / 4) * (X i - Xbar)) / 3 ∧
        0 ≤ (1 - (3 / 4) * (X i - Xbar)) / 3) ∧
      (∑ i : Fin 3, (1 + (3 / 4) * (X i - Xbar)) / 3) = 1 ∧
      (∑ i : Fin 3, (1 - (3 / 4) * (X i - Xbar)) / 3) = 1) ∧
    (∀ (ε r U' V' w rem : ℝ), 0 < U' → 0 < V' →
      let T : ℝ := (200 / 63) * U' * V'
      let Pclip : ℝ := (1 - ((1 + ε - r) / 3) * (3 * w - 1) + rem) / 9
      let Psign : ℝ := (1 - (63 / (200 * U' * V')) * rem) / 9
      let ηloc : ℝ := (2 / 3) * (1 + ε - r) / (1 + T)
      (Pclip + T * Psign) / (1 + T) = qutritWernerTarget ηloc w) ∧
    (let U' : ℝ := Real.sqrt (10 / 9)
     let V' : ℝ := Real.sqrt (qutritVbSq qutritEps - (qutritR qutritEps) ^ 2 / 2)
     let T : ℝ := (200 / 63) * U' * V'
     let ηloc : ℝ := (2 / 3) * (1 + qutritEps - qutritR qutritEps) / (1 + T)
     0 < qutritVbSq qutritEps - (qutritR qutritEps) ^ 2 / 2 ∧
     U' * V' < 18447 / 1000000 ∧
     (34204870000 / 49642589019 : ℝ) < ηloc ∧
     (68902268 / 100000000 : ℝ) < (34204870000 / 49642589019 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: centered qutrit sign-law validity
    intro X hX Xbar
    have h0 := abs_le.mp (hX 0)
    have h1 := abs_le.mp (hX 1)
    have h2 := abs_le.mp (hX 2)
    have hXbar : Xbar = (X 0 + X 1 + X 2) / 3 := by
      dsimp only [Xbar]; rw [Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hbound : |X i - Xbar| ≤ 4 / 3 := by
        rw [hXbar, abs_le]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl <;> constructor <;> linarith
      have hle := abs_le.mp hbound
      exact ⟨hbound, by linarith, by linarith⟩
    · rw [Fin.sum_univ_three, hXbar]; ring
    · rw [Fin.sum_univ_three, hXbar]; ring
  · -- Part 2: exact residual cancellation
    intro ε r U' V' w rem hU hV T Pclip Psign ηloc
    have hUV : U' * V' ≠ 0 := ne_of_gt (mul_pos hU hV)
    have hT_pos : 0 < 1 + T := by
      dsimp only [T]; nlinarith [mul_pos hU hV]
    have hT1 : 1 + T ≠ 0 := ne_of_gt hT_pos
    unfold qutritWernerTarget
    dsimp only [Pclip, Psign, ηloc, T] at hT1 ⊢
    field_simp [hUV, hT1]
    ring
  · -- Part 3: numerical visibility bound
    intro U' V' T ηloc
    have hVb : qutritVbSq qutritEps = 4625 / 12943872 := by unfold qutritVbSq qutritEps; norm_num
    have hR : qutritR qutritEps = 24075 / 2382032 := by unfold qutritR qutritEps; norm_num
    have hVsq_pos : 0 < qutritVbSq qutritEps - (qutritR qutritEps) ^ 2 / 2 := by
      rw [hVb, hR]; norm_num
    have hUV_lt : U' * V' < 18447 / 1000000 := by
      dsimp only [U', V']
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10 / 9), Real.sqrt_lt' (by norm_num), hVb, hR]
      norm_num
    have hT_lt : T < (200 / 63 : ℝ) * (18447 / 1000000) := by
      dsimp only [T]; linarith
    have hT_nn : 0 ≤ T := by
      dsimp only [T, U', V']
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hη_gt : (34204870000 / 49642589019 : ℝ) < ηloc := by
      dsimp only [ηloc]
      have hnum : (2 / 3 : ℝ) * (1 + qutritEps - qutritR qutritEps) =
          (2 / 3 : ℝ) * (1 + 5 / 48 - 24075 / 2382032) := by
        rw [hR]; unfold qutritEps; ring
      have hexact : ((2 / 3 : ℝ) * (1 + 5 / 48 - 24075 / 2382032)) /
          (1 + (200 / 63 : ℝ) * (18447 / 1000000)) = 34204870000 / 49642589019 := by norm_num
      rw [hnum, ← hexact]
      apply div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    exact ⟨hVsq_pos, hUV_lt, hη_gt, by norm_num⟩

end WernerSteeringBell
