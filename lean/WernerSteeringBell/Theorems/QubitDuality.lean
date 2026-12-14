-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T09 — Elevation Map Algebra, Pairwise Norm Bound, Edge-Allocation Sufficiency, Four-Vertex Deletion, and Reduced Triangle Bound
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

private lemma t09_dot3_symm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3, Fin.sum_univ_three]; ring

private lemma t09_normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  rw [Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma t09_cauchy_schwarz (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold normSq3 dot3
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

private lemma t09_norm3_add_le (u v : Fin 3 → ℝ) :
    norm3 (fun k => u k + v k) ≤ norm3 u + norm3 v := by
  unfold norm3
  have h1 : 0 ≤ normSq3 u := t09_normSq3_nonneg u
  have h2 : 0 ≤ normSq3 v := t09_normSq3_nonneg v
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : normSq3 (fun k => u k + v k) = normSq3 u + 2 * dot3 u v + normSq3 v := by
    unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
  have hcs : dot3 u v ≤ Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le (t09_cauchy_schwarz u v)
  rw [hexp, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  linarith

private lemma t09_four_vertex_deletion (u : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hu : ∀ i, normSq3 (u i) = 1) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_sum : (∑ i, lam i) = 1) (hbal : ∀ k : Fin 3, (∑ i : Fin 4, lam i * u i k) = 0) :
    (∀ i, lam i ≤ 1 / 2) ∧
    ∃ i₀ : Fin 4,
      let s' : Fin 3 → ℝ := fun k => ∑ i ∈ Finset.univ.erase i₀, u i k
      normSq3 s' ≤ 1 ∧
      8 ≤ ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (Finset.univ.erase i₀).filter (· ≠ i),
        normSq3 (fun k => u i k - u j k) / 2 := by
  have hlam_le : ∀ i : Fin 4, lam i ≤ 1 / 2 := by
    intro i
    have hvec : ∀ k : Fin 3, lam i * u i k = -(∑ j ∈ Finset.univ.erase i, lam j * u j k) := by
      intro k
      have hk := hbal k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      linarith
    have hdot : dot3 (fun k => lam i * u i k) (u i) = lam i := by
      have h1 : dot3 (fun k => lam i * u i k) (u i) = lam i * normSq3 (u i) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
      rw [h1, hu i, mul_one]
    have hdot_neg : dot3 (fun k => lam i * u i k) (u i) =
        -(∑ j ∈ Finset.univ.erase i, lam j * dot3 (u j) (u i)) := by
      unfold dot3
      simp_rw [hvec, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    have hdot_le : ∀ j : Fin 4, -1 ≤ dot3 (u j) (u i) := by
      intro j
      have hcs := t09_cauchy_schwarz (u j) (u i)
      rw [hu j, hu i, mul_one] at hcs
      nlinarith
    have hsum_neg : -(∑ j ∈ Finset.univ.erase i, lam j * dot3 (u j) (u i)) ≤
        ∑ j ∈ Finset.univ.erase i, lam j := by
      have h1 : ∑ j ∈ Finset.univ.erase i, -(lam j * dot3 (u j) (u i)) ≤
          ∑ j ∈ Finset.univ.erase i, lam j := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [hlam_nn j, hdot_le j]
      rwa [Finset.sum_neg_distrib] at h1
    have hrest : (∑ j ∈ Finset.univ.erase i, lam j) = 1 - lam i := by
      have h1 := hlam_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      linarith
    linarith [hdot, hdot_neg, hsum_neg, hrest]
  refine ⟨hlam_le, ?_⟩
  let s0 : Fin 3 → ℝ := fun k => ∑ i : Fin 4, u i k
  have hhalf : ∀ k : Fin 3, s0 k / 2 = ∑ i : Fin 4, (1 / 2 - lam i) * u i k := by
    intro k
    dsimp only [s0]
    have h1 : ∑ i : Fin 4, (1 / 2 - lam i) * u i k =
        (1 / 2) * (∑ i : Fin 4, u i k) - (∑ i : Fin 4, lam i * u i k) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hbal k, sub_zero]; ring
  have hw_sum : (∑ i : Fin 4, (1 / 2 - lam i)) = 1 := by
    rw [Finset.sum_sub_distrib, hlam_sum]
    simp; norm_num
  have havg : ∑ i : Fin 4, (1 / 2 - lam i) * dot3 s0 (u i) = normSq3 s0 / 2 := by
    have h1 : normSq3 s0 / 2 = dot3 s0 (fun k => s0 k / 2) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
    rw [h1]
    unfold dot3
    simp_rw [hhalf, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _; ring
  have hex : ∃ i₀ : Fin 4, normSq3 s0 / 2 ≤ dot3 s0 (u i₀) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ i : Fin 4, (1 / 2 - lam i) * dot3 s0 (u i) <
        ∑ i : Fin 4, (1 / 2 - lam i) * (normSq3 s0 / 2) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hno i)) (by linarith [hlam_le i])
      · have hpos_ex : ∃ i : Fin 4, 0 < 1 / 2 - lam i := by
          by_contra hall
          push Not at hall
          have hle0 : (∑ i : Fin 4, (1 / 2 - lam i)) ≤ 0 :=
            Finset.sum_nonpos (fun i _ => hall i)
          linarith
        rcases hpos_ex with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hno i) hi⟩
    rw [← Finset.sum_mul, hw_sum, one_mul] at hlt
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨i₀, ?_, ?_⟩
  · have hs'_eq : ∀ k : Fin 3, (∑ i ∈ Finset.univ.erase i₀, u i k) = s0 k - u i₀ k := by
      intro k
      dsimp only [s0]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      ring
    have hnorm : normSq3 (fun k => ∑ i ∈ Finset.univ.erase i₀, u i k) =
        normSq3 s0 - 2 * dot3 s0 (u i₀) + normSq3 (u i₀) := by
      unfold normSq3 dot3
      simp_rw [hs'_eq, Fin.sum_univ_three]
      ring
    rw [hnorm, hu i₀]
    linarith
  · let E := Finset.univ.erase i₀
    have hcardE : E.card = 3 := by
      dsimp only [E]; rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; decide
    have hs'_le : normSq3 (fun k => ∑ i ∈ E, u i k) ≤ 1 := by
      have hs'_eq : ∀ k : Fin 3, (∑ i ∈ E, u i k) = s0 k - u i₀ k := by
        intro k; dsimp only [E, s0]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
      have hnorm : normSq3 (fun k => ∑ i ∈ E, u i k) =
          normSq3 s0 - 2 * dot3 s0 (u i₀) + normSq3 (u i₀) := by
        unfold normSq3 dot3; simp_rw [hs'_eq, Fin.sum_univ_three]; ring
      rw [hnorm, hu i₀]; linarith
    have hsum_all : (∑ i ∈ E, ∑ j ∈ E, normSq3 (fun k => u i k - u j k) / 2) =
        9 - normSq3 (fun k => ∑ i ∈ E, u i k) := by
      have hexp : ∀ i j : Fin 4, normSq3 (fun k => u i k - u j k) / 2 = 1 - dot3 (u i) (u j) := by
        intro i j
        have h1 : normSq3 (fun k => u i k - u j k) =
            normSq3 (u i) + normSq3 (u j) - 2 * dot3 (u i) (u j) := by
          unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
        rw [h1, hu i, hu j]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, hcardE, nsmul_eq_mul]
      have hdot_sum : (∑ i ∈ E, ∑ j ∈ E, dot3 (u i) (u j)) = normSq3 (fun k => ∑ i ∈ E, u i k) := by
        unfold normSq3 dot3
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [hdot_sum]; norm_num
    have hdiag : ∑ i ∈ E, ∑ j ∈ E.filter (· ≠ i), normSq3 (fun k => u i k - u j k) / 2 =
        ∑ i ∈ E, ∑ j ∈ E, normSq3 (fun k => u i k - u j k) / 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      symm
      rw [← Finset.sum_filter_add_sum_filter_not E (· ≠ i)]
      have hzero : ∑ j ∈ E.filter (fun x => ¬x ≠ i), normSq3 (fun k => u i k - u j k) / 2 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j = i := by simpa using (Finset.mem_filter.mp hj).2
        subst hji
        unfold normSq3 dot3; simp
      rw [hzero, add_zero]
    rw [hdiag, hsum_all]
    linarith

private lemma t09_reduced_edge_bound (x : Fin 3 → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) (hsum : (∑ e, x e) = 1) (e : Fin 3) :
    gRed (x e) ≤ Real.sin (Real.pi * x e) *
      Real.sqrt (2 / ∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_nn : ∀ j : Fin 3, 0 ≤ Real.sin (Real.pi * x j) := fun j =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt hpi_pos) (hx j).1)
      (by nlinarith [(hx j).2, hpi_pos])
  have hcos_nn : 0 ≤ Real.cos (Real.pi * x e) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [(hx e).1, hpi_pos], by nlinarith [(hx e).2, hpi_pos]⟩
  have hcos_le1 : Real.cos (Real.pi * x e) ≤ 1 := Real.cos_le_one _
  by_cases hxe0 : x e = 0
  · unfold gRed
    rw [hxe0, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · have hxe_pos : 0 < x e := lt_of_le_of_ne (hx e).1 (Ne.symm hxe0)
    have hsin_pos : 0 < Real.sin (Real.pi * x e) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi_pos hxe_pos) (by nlinarith [(hx e).2, hpi_pos])
    -- Label the other two edges
    have hother : ∃ B C : ℝ,
        (∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2) =
          (Real.sin (Real.pi * x e)) ^ 2 + (Real.sin B) ^ 2 + (Real.sin C) ^ 2 ∧
        B + C = Real.pi - Real.pi * x e := by
      rw [Fin.sum_univ_three] at hsum ⊢
      have he : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
      rcases he with rfl | rfl | rfl
      · exact ⟨Real.pi * x 1, Real.pi * x 2, by ring, by nlinarith⟩
      · exact ⟨Real.pi * x 0, Real.pi * x 2, by ring, by nlinarith⟩
      · exact ⟨Real.pi * x 0, Real.pi * x 1, by ring, by nlinarith⟩
    rcases hother with ⟨B, C, hsum_sq, hBC⟩
    have hsin2_BC : (Real.sin B) ^ 2 + (Real.sin C) ^ 2 ≤ 1 + Real.cos (Real.pi * x e) := by
      have hid : (Real.sin B) ^ 2 + (Real.sin C) ^ 2 =
          1 - Real.cos (B + C) * Real.cos (B - C) := by
        rw [Real.cos_add, Real.cos_sub]
        have hB := Real.sin_sq_add_cos_sq B
        have hC := Real.sin_sq_add_cos_sq C
        nlinarith
      rw [hid, hBC, Real.cos_pi_sub]
      have hle : Real.cos (B - C) ≤ 1 := Real.cos_le_one _
      nlinarith
    have hdenom_le : (∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2) ≤
        (1 + Real.cos (Real.pi * x e)) * (2 - Real.cos (Real.pi * x e)) := by
      rw [hsum_sq]
      have hsq := Real.sin_sq_add_cos_sq (Real.pi * x e)
      nlinarith
    have hdenom_pos : 0 < ∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2 := by
      rw [hsum_sq]
      nlinarith [sq_pos_of_pos hsin_pos, sq_nonneg (Real.sin B), sq_nonneg (Real.sin C)]
    unfold gRed
    rw [← Real.sqrt_sq (le_of_lt hsin_pos), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have h1 : (Real.sin (Real.pi * x e)) ^ 2 * (2 / ∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2) =
        2 * (Real.sin (Real.pi * x e)) ^ 2 / ∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2 := by ring
    rw [h1, div_le_div_iff₀ (by linarith) hdenom_pos]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * x e)
    have hsin_eq : (Real.sin (Real.pi * x e)) ^ 2 =
        (1 - Real.cos (Real.pi * x e)) * (1 + Real.cos (Real.pi * x e)) := by linarith
    rw [hsin_eq]
    have hfactor : 0 ≤ 2 * (1 - Real.cos (Real.pi * x e)) := by linarith
    nlinarith

theorem t09_qubit_inclusion_duality_and_four_vertex :
    (∀ b₁ b₂ R : ℝ, 0 < b₁ → 0 < b₂ → 0 < R →
      1 / elevMap b₁ R - 2 = (b₁ / (b₁ + 1 / 2)) * (1 / R - 2) ∧
      elevMap b₁ (elevMap b₂ R) = elevMap b₂ (elevMap b₁ R)) ∧
    (∀ b R₁ R₂ : ℝ, 0 < b → 0 < R₁ → R₁ < R₂ → elevMap b R₁ < elevMap b R₂) ∧
    (∀ b₁ b₂ R : ℝ, 0 < b₁ → b₁ < b₂ → 1 / 2 < R → elevMap b₁ R < elevMap b₂ R) ∧
    (∀ α₁ α₂ : ℝ, 0 ≤ α₁ → α₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ 1 →
      0 ≤ 1 - α₂ ∧ 0 ≤ α₂ * (1 - α₁) ∧ 0 ≤ α₂ * α₁ ∧
      (1 - α₂) + α₂ * (1 - α₁) + α₂ * α₁ = 1) ∧
    (∀ (u v : Fin 3 → ℝ) (r₁ r₂ l : ℝ),
      normSq3 u = 1 → normSq3 v = 1 → 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ l →
      normSq3 (fun i => u i - v i) = 4 * l ^ 2 →
      (r₁ + r₂) * l ≤ norm3 (fun i => r₁ * u i - r₂ * v i)) ∧
    (∀ (R v b : ℝ) (r x l p : Fin 3 → ℝ) (Pval : ℝ),
      0 < R → 0 < b →
      (∀ e, 0 < r e) →
      (∀ e, 0 ≤ p e) → (∑ e, p e) = b →
      (∀ e, 0 ≤ l e / 4 - v * x e + p e * (l e - v / R)) →
      (∀ e : Fin 3, ((r e + r (e + 1)) / 2) * (R * l e - v) ≤ Pval) →
      0 ≤ (∑ e : Fin 3, ((r e + r (e + 1)) / 2) * (l e / 4 - v * x e)) + (b / R) * Pval) ∧
    (∀ (u : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ),
      (∀ i, normSq3 (u i) = 1) →
      (∀ i, 0 ≤ lam i) → (∑ i, lam i) = 1 →
      (∀ k : Fin 3, (∑ i : Fin 4, lam i * u i k) = 0) →
      (∀ i, lam i ≤ 1 / 2) ∧
      ∃ i₀ : Fin 4,
        let s' : Fin 3 → ℝ := fun k => ∑ i ∈ Finset.univ.erase i₀, u i k
        normSq3 s' ≤ 1 ∧
        8 ≤ ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (Finset.univ.erase i₀).filter (· ≠ i),
          normSq3 (fun k => u i k - u j k) / 2) ∧
    (∀ x : Fin 3 → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1 / 2) → (∑ e, x e) = 1 →
      ∀ e : Fin 3, gRed (x e) ≤ Real.sin (Real.pi * x e) *
        Real.sqrt (2 / ∑ j : Fin 3, (Real.sin (Real.pi * x j)) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, t09_four_vertex_deletion, t09_reduced_edge_bound⟩
  · -- Part 1: M_b reciprocal identity and commutativity
    intro b₁ b₂ R hb₁ hb₂ hR
    unfold elevMap
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hb1_half : b₁ + 1 / 2 ≠ 0 := by linarith
    have h1b1 : 1 / 2 + b₁ ≠ 0 := by linarith
    have h1b2 : 1 / 2 + b₂ ≠ 0 := by linarith
    have hRb1 : R + b₁ ≠ 0 := by linarith
    have hRb2 : R + b₂ ≠ 0 := by linarith
    have hden1 : R * (1 / 2 + b₂) / (R + b₂) + b₁ ≠ 0 := by
      have : 0 < R * (1 / 2 + b₂) / (R + b₂) + b₁ := by positivity
      exact ne_of_gt this
    have hden2 : R * (1 / 2 + b₁) / (R + b₁) + b₂ ≠ 0 := by
      have : 0 < R * (1 / 2 + b₁) / (R + b₁) + b₂ := by positivity
      exact ne_of_gt this
    constructor
    · field_simp [hR0, hb1_half, h1b1, hRb1]; ring
    · field_simp [hRb1, hRb2, hden1, hden2]; ring
  · -- Part 2: M_b strictly increasing in R
    intro b R₁ R₂ hb hR₁ hlt
    unfold elevMap
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < b * (1 / 2 + b) := by positivity
    nlinarith
  · -- Part 3: M_b strictly increasing in b when R > 1/2
    intro b₁ b₂ R hb₁ hlt hR
    unfold elevMap
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < R * (R - 1 / 2) := by nlinarith
    nlinarith
  · -- Part 4: two-stage branch weights
    intro α₁ α₂ h10 h11 h20 h21
    exact ⟨by linarith, mul_nonneg h20 (by linarith), mul_nonneg h20 h10, by ring⟩
  · -- Part 5: pairwise norm inequality
    intro u v r₁ r₂ l hu hv hr₁ hr₂ hl hdiff
    unfold norm3
    apply Real.le_sqrt_of_sq_le
    have hdot : dot3 u v = 1 - 2 * l ^ 2 := by
      have h1 : normSq3 (fun i => u i - v i) = normSq3 u + normSq3 v - 2 * dot3 u v := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
      rw [hu, hv] at h1
      linarith
    have hl2 : l ^ 2 ≤ 1 := by
      have hcs := t09_cauchy_schwarz u v
      rw [hu, hv, mul_one, hdot] at hcs
      nlinarith
    have hexp : normSq3 (fun i => r₁ * u i - r₂ * v i) =
        r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * dot3 u v := by
      have h1 : normSq3 (fun i => r₁ * u i - r₂ * v i) =
          r₁ ^ 2 * normSq3 u + r₂ ^ 2 * normSq3 v - 2 * r₁ * r₂ * dot3 u v := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring
      rw [h1, hu, hv]; ring
    rw [hexp, hdot]
    nlinarith [sq_nonneg (r₁ - r₂)]
  · -- Part 6: edge-allocation dual sufficiency
    intro R v b r x l p Pval hR hb hr hp hp_sum hedge hP
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hsum_ge : 0 ≤ ∑ e : Fin 3,
        ((r e + r (e + 1)) / 2) * (l e / 4 - v * x e + p e * (l e - v / R)) := by
      apply Finset.sum_nonneg
      intro e _
      have hr_pos : 0 ≤ (r e + r (e + 1)) / 2 := by linarith [hr e, hr (e + 1)]
      exact mul_nonneg hr_pos (hedge e)
    have hsplit : ∑ e : Fin 3,
        ((r e + r (e + 1)) / 2) * (l e / 4 - v * x e + p e * (l e - v / R)) =
        (∑ e : Fin 3, ((r e + r (e + 1)) / 2) * (l e / 4 - v * x e)) +
        ∑ e : Fin 3, (p e / R) * (((r e + r (e + 1)) / 2) * (R * l e - v)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      field_simp [hR_ne]
    have hPsum : ∑ e : Fin 3, (p e / R) * (((r e + r (e + 1)) / 2) * (R * l e - v)) ≤
        (b / R) * Pval := by
      calc ∑ e : Fin 3, (p e / R) * (((r e + r (e + 1)) / 2) * (R * l e - v))
          ≤ ∑ e : Fin 3, (p e / R) * Pval := by
            apply Finset.sum_le_sum
            intro e _
            exact mul_le_mul_of_nonneg_left (hP e) (div_nonneg (hp e) (le_of_lt hR))
        _ = (∑ e : Fin 3, p e / R) * Pval := (Finset.sum_mul _ _ _).symm
        _ = (b / R) * Pval := by
            have hdiv : ∑ e : Fin 3, p e / R = (∑ e : Fin 3, p e) / R := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            rw [hdiv, hp_sum]
    linarith

end WernerSteeringBell
