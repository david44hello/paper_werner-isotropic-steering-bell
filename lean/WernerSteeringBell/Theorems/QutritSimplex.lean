-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of T07 — Two-Qutrit Simplex Projection KKT Geometry and Exact Moment Integrals
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

private lemma t07_sorted_kkt (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c = 1)
    (τ : ℝ) (hτ : τ = max (max (c - 1) ((b + c - 1) / 2)) 0) :
    max (a - τ) 0 + max (b - τ) 0 + max (c - τ) 0 = 1 := by
  by_cases ha : 0 ≤ a
  · have hτ0 : τ = 0 := by
      rw [hτ, max_eq_right]
      exact max_le (by linarith) (by linarith)
    rw [hτ0]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · push Not at ha
    by_cases hmid : 0 ≤ a + 2 * b
    · have hτ1 : τ = (b + c - 1) / 2 := by
        have hpos : 0 ≤ max (c - 1) ((b + c - 1) / 2) := le_max_of_le_right (by linarith)
        rw [hτ, max_eq_left hpos, max_eq_right (by linarith)]
      rw [hτ1]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · push Not at hmid
      have hτ2 : τ = c - 1 := by
        have hpos : 0 ≤ max (c - 1) ((b + c - 1) / 2) := le_max_of_le_left (by linarith)
        rw [hτ, max_eq_left hpos, max_eq_left (by linarith)]
      rw [hτ2]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      linarith

private lemma t07_sum_proj_eq_one (q : Fin 3 → ℝ) (hsum : (∑ j : Fin 3, q j) = 1) :
    (∑ j : Fin 3, qutritProj q j) = 1 := by
  rw [Fin.sum_univ_three] at hsum ⊢
  simp only [qutritProj, posPart]
  set a := q 0; set b := q 1; set c := q 2
  have hshift_eq : qutritShift q =
      max (max (max (a - 1) (b - 1)) (c - 1))
        (max (max ((a + b - 1) / 2) ((a + c - 1) / 2)) (max ((b + c - 1) / 2) 0)) := rfl
  have hsym : ∀ x y z : ℝ,
      x ≤ y → y ≤ z → x + y + z = 1 →
      qutritShift q = max (max (z - 1) ((y + z - 1) / 2)) 0 →
      max (x - qutritShift q) 0 + max (y - qutritShift q) 0 + max (z - qutritShift q) 0 = 1 :=
    fun x y z hxy hyz hs hτ => t07_sorted_kkt x y z hxy hyz hs (qutritShift q) hτ
  have hmax_perm : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
      (a ≤ z ∧ b ≤ z ∧ c ≤ z) →
      (a + b ≤ y + z ∧ a + c ≤ y + z ∧ b + c ≤ y + z) →
      (z = a ∨ z = b ∨ z = c) →
      ((y + z = a + b) ∨ (y + z = a + c) ∨ (y + z = b + c)) →
      qutritShift q = max (max (z - 1) ((y + z - 1) / 2)) 0 := by
    intro x y z _ _ _ _ _ hz hpair hzmem hpmem
    rw [hshift_eq]
    apply le_antisymm
    · apply max_le
      · apply max_le
        · apply max_le
          · exact le_trans (by linarith [hz.1]) (le_trans (le_max_left _ _) (le_max_left _ _))
          · exact le_trans (by linarith [hz.2.1]) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (by linarith [hz.2.2]) (le_trans (le_max_left _ _) (le_max_left _ _))
      · apply max_le
        · apply max_le
          · exact le_trans (by linarith [hpair.1]) (le_trans (le_max_right _ _) (le_max_left _ _))
          · exact le_trans (by linarith [hpair.2.1]) (le_trans (le_max_right _ _) (le_max_left _ _))
        · apply max_le
          · exact le_trans (by linarith [hpair.2.2]) (le_trans (le_max_right _ _) (le_max_left _ _))
          · exact le_max_right _ _
    · apply max_le
      · apply max_le
        · rcases hzmem with rfl | rfl | rfl
          · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · rcases hpmem with h | h | h <;> rw [h]
          · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hsym a b c hab hbc hsum
        (hmax_perm a b c hab hbc (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          ⟨by linarith, by linarith, le_rfl⟩ ⟨by linarith, by linarith, le_rfl⟩
          (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
    · rcases le_total a c with hac | hca
      · have h := hsym a c b hac hcb (by linarith)
          (hmax_perm a c b hac hcb (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
            ⟨by linarith, le_rfl, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by ring))))
        linarith
      · have h := hsym c a b hca hab (by linarith)
          (hmax_perm c a b hca hab (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
            ⟨by linarith, le_rfl, by linarith⟩ ⟨le_rfl, by linarith, by linarith⟩
            (Or.inr (Or.inl rfl)) (Or.inl rfl))
        linarith
  · rcases le_total a c with hac | hca
    · have h := hsym b a c hba hac (by linarith)
        (hmax_perm b a c hba hac (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
          ⟨by linarith, by linarith, le_rfl⟩ ⟨by linarith, le_rfl, by linarith⟩
          (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
      linarith
    · rcases le_total b c with hbc | hcb
      · have h := hsym b c a hbc hca (by linarith)
          (hmax_perm b c a hbc hca (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
            ⟨le_rfl, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
            (Or.inl rfl) (Or.inr (Or.inl (by ring))))
        linarith
      · have h := hsym c b a hcb hba (by linarith)
          (hmax_perm c b a hcb hba (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
            ⟨le_rfl, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
            (Or.inl rfl) (Or.inl (by ring)))
        linarith

theorem t07_qutrit_simplex_projection_and_moments :
    (∀ q : Fin 3 → ℝ, (∑ j, q j) = 1 →
      (∀ j, 0 ≤ qutritProj q j) ∧
      (∑ j, qutritProj q j) = 1 ∧
      0 ≤ qutritShift q ∧
      (∑ j, qutritDelta q j) = 0 ∧
      (∑ j, qutritProj q j * qutritDelta q j) = -(qutritShift q) ∧
      (∑ j, q j * qutritDelta q j) = -(qutritShift q) - qutritD0 q) ∧
    (∀ (a u t : ℝ), 0 ≤ u → u ≤ a → 0 ≤ t → t ≤ 1 →
      let q : Fin 3 → ℝ := ![(-u), u / 2 + t, 1 + u / 2 - t]
      (∑ j, q j) = 1 ∧ qutritShift q = u / 2 ∧ qutritD0 q = 3 * u ^ 2 / 2) ∧
    (∀ (a u y : ℝ), 0 ≤ u → u ≤ a → -u ≤ y → y ≤ u / 2 →
      let q : Fin 3 → ℝ := ![(-u), y, 1 + u - y]
      (∑ j, q j) = 1 ∧ qutritShift q = u - y ∧ qutritD0 q = 2 * (u ^ 2 + y ^ 2 - u * y)) ∧
    (∀ ε : ℝ, 0 < ε →
      let a : ℝ := ε / 3
      let edgeTau : ℝ := ∫ u in (0 : ℝ)..a, ∫ _t in (0 : ℝ)..(1 : ℝ), u / 2
      let edgeD0 : ℝ := ∫ u in (0 : ℝ)..a, ∫ _t in (0 : ℝ)..(1 : ℝ), 3 * u ^ 2 / 2
      let vertTau : ℝ := 2 * (∫ u in (0 : ℝ)..a, ∫ y in (-u)..(u / 2), (u - y))
      let vertD0 : ℝ := 2 * (∫ u in (0 : ℝ)..a, ∫ y in (-u)..(u / 2), 2 * (u ^ 2 + y ^ 2 - u * y))
      let dens : ℝ := 2 / (1 + ε) ^ 2
      edgeTau = a ^ 2 / 4 ∧ edgeD0 = a ^ 3 / 2 ∧
      vertTau = 5 * a ^ 3 / 4 ∧ vertD0 = 9 * a ^ 4 / 4 ∧
      (1 / 2 : ℝ) + 3 * a + 6 * (3 * a ^ 2 / 4) = (1 + ε) ^ 2 / 2 ∧
      3 * (dens * (3 * edgeD0 + 3 * vertD0)) = qutritVbSq ε ∧
      (6 / (1 + ε)) * (dens * (3 * (edgeTau + edgeD0) + 3 * (vertTau + vertD0))) = qutritR ε) ∧
    qutritVbSq qutritEps = 4625 / 12943872 ∧
    qutritR qutritEps = 24075 / 2382032 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: KKT properties
    intro q hsum
    have hproj_nn : ∀ j, 0 ≤ qutritProj q j := fun j => le_max_right _ _
    have hproj_sum : (∑ j, qutritProj q j) = 1 := t07_sum_proj_eq_one q hsum
    have hshift_nn : 0 ≤ qutritShift q := by
      unfold qutritShift
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hdelta_sum : (∑ j, qutritDelta q j) = 0 := by
      simp only [qutritDelta, Finset.sum_sub_distrib, hproj_sum, hsum, sub_self]
    have hcd : (∑ j, qutritProj q j * qutritDelta q j) = -(qutritShift q) := by
      have hterm : ∀ j : Fin 3, qutritProj q j * qutritDelta q j = qutritProj q j * -(qutritShift q) := by
        intro j
        simp only [qutritProj, qutritDelta, posPart]
        by_cases h : qutritShift q ≤ q j
        · rw [max_eq_left (by linarith)]; ring
        · push Not at h
          rw [max_eq_right (by linarith)]; ring
      simp_rw [hterm, ← Finset.sum_mul, hproj_sum, one_mul]
    have hqd : (∑ j, q j * qutritDelta q j) = -(qutritShift q) - qutritD0 q := by
      have hterm : ∀ j : Fin 3,
          q j * qutritDelta q j = qutritProj q j * qutritDelta q j - (qutritDelta q j) ^ 2 := by
        intro j; unfold qutritDelta; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hcd]
      rfl
    exact ⟨hproj_nn, hproj_sum, hshift_nn, hdelta_sum, hcd, hqd⟩
  · -- Part 2: edge-strip closed form
    intro a u t hu _ ht0 ht1 q
    have hq0 : q 0 = -u := rfl
    have hq1 : q 1 = u / 2 + t := rfl
    have hq2 : q 2 = 1 + u / 2 - t := rfl
    have hsum : (∑ j : Fin 3, q j) = 1 := by
      rw [Fin.sum_univ_three, hq0, hq1, hq2]; ring
    have hshift : qutritShift q = u / 2 := by
      unfold qutritShift
      rw [hq0, hq1, hq2]
      apply le_antisymm
      · apply max_le
        · apply max_le
          · exact max_le (by linarith) (by linarith)
          · linarith
        · apply max_le
          · exact max_le (by linarith) (by linarith)
          · exact max_le (by linarith) (by linarith)
      · calc u / 2 = (u / 2 + t + (1 + u / 2 - t) - 1) / 2 := by ring
          _ ≤ max ((u / 2 + t + (1 + u / 2 - t) - 1) / 2) 0 := le_max_left _ _
          _ ≤ max (max ((-u + (u / 2 + t) - 1) / 2) ((-u + (1 + u / 2 - t) - 1) / 2))
                (max ((u / 2 + t + (1 + u / 2 - t) - 1) / 2) 0) := le_max_right _ _
          _ ≤ _ := le_max_right _ _
    have hD0 : qutritD0 q = 3 * u ^ 2 / 2 := by
      unfold qutritD0 qutritDelta qutritProj posPart
      rw [Fin.sum_univ_three, hshift, hq0, hq1, hq2]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    exact ⟨hsum, hshift, hD0⟩
  · -- Part 3: vertex-region closed form
    intro a u y hu _ hy1 hy2 q
    have hq0 : q 0 = -u := rfl
    have hq1 : q 1 = y := rfl
    have hq2 : q 2 = 1 + u - y := rfl
    have hsum : (∑ j : Fin 3, q j) = 1 := by
      rw [Fin.sum_univ_three, hq0, hq1, hq2]; ring
    have hshift : qutritShift q = u - y := by
      unfold qutritShift
      rw [hq0, hq1, hq2]
      apply le_antisymm
      · apply max_le
        · apply max_le
          · exact max_le (by linarith) (by linarith)
          · linarith
        · apply max_le
          · exact max_le (by linarith) (by linarith)
          · exact max_le (by linarith) (by linarith)
      · have hval : u - y = (1 + u - y) - 1 := by ring
        rw [hval]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hD0 : qutritD0 q = 2 * (u ^ 2 + y ^ 2 - u * y) := by
      unfold qutritD0 qutritDelta qutritProj posPart
      rw [Fin.sum_univ_three, hshift, hq0, hq1, hq2]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    exact ⟨hsum, hshift, hD0⟩
  · -- Part 4: exact iterated integrals and moment formulas
    intro ε hε a edgeTau edgeD0 vertTau vertD0 dens
    have hε1 : 1 + ε ≠ 0 := by linarith
    have hedgeTau : edgeTau = a ^ 2 / 4 := by
      dsimp only [edgeTau]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_id]
      ring
    have hedgeD0 : edgeD0 = a ^ 3 / 2 := by
      dsimp only [edgeD0]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      have hrew : (fun u : ℝ => 3 * u ^ 2 / 2) = (fun u : ℝ => (3 / 2 : ℝ) * u ^ 2) := by
        ext u; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hvertTau : vertTau = 5 * a ^ 3 / 4 := by
      dsimp only [vertTau]
      have hinner : ∀ u : ℝ, (∫ y in (-u)..(u / 2), (u - y)) = (15 / 8 : ℝ) * u ^ 2 := by
        intro u
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (show IntervalIntegrable (fun y : ℝ => y) MeasureTheory.volume (-u) (u / 2) from
            continuous_id.intervalIntegrable (-u) (u / 2)),
          intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul]
        ring
      simp_rw [hinner]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    have hvertD0 : vertD0 = 9 * a ^ 4 / 4 := by
      dsimp only [vertD0]
      have hinner : ∀ u : ℝ,
          (∫ y in (-u)..(u / 2), 2 * (u ^ 2 + y ^ 2 - u * y)) = (9 / 2 : ℝ) * u ^ 3 := by
        intro u
        rw [intervalIntegral.integral_const_mul]
        have h1 : IntervalIntegrable (fun y : ℝ => u ^ 2 + y ^ 2) MeasureTheory.volume (-u) (u / 2) :=
          (continuous_const.add (continuous_pow 2)).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun y : ℝ => u * y) MeasureTheory.volume (-u) (u / 2) :=
          (continuous_const.mul continuous_id).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_add intervalIntegrable_const
            ((continuous_pow 2).intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_pow,
          intervalIntegral.integral_const_mul, integral_id]
        simp only [smul_eq_mul]
        norm_num; ring
      simp_rw [hinner]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    refine ⟨hedgeTau, hedgeD0, hvertTau, hvertD0, ?_, ?_, ?_⟩
    · dsimp only [a]; ring
    · rw [hedgeD0, hvertD0]
      dsimp only [dens, a]; unfold qutritVbSq
      field_simp [hε1]; ring
    · rw [hedgeTau, hedgeD0, hvertTau, hvertD0]
      dsimp only [dens, a]; unfold qutritR
      field_simp [hε1]; ring
  · -- Part 5: V_B^2(5/48)
    unfold qutritVbSq qutritEps; norm_num
  · -- Part 6: r(5/48)
    unfold qutritR qutritEps; norm_num

end WernerSteeringBell
