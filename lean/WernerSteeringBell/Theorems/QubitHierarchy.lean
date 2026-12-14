-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T12 — Sign-Matrix Frobenius Support Inequality and Certified Two-Qubit Hierarchy
-/

@[expose] public section

open scoped BigOperators

namespace WernerSteeringBell

private def t12_sign (b : Bool) : ℝ := if b then 1 else -1

private lemma t12_sum_sign_mul {n : ℕ} (i₁ i₂ : Fin n) :
    (∑ a : Fin n → Bool, t12_sign (a i₁) * t12_sign (a i₂)) =
      if i₁ = i₂ then (2 : ℝ) ^ n else 0 := by
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte]
    have hsq : ∀ a : Fin n → Bool, t12_sign (a i₁) * t12_sign (a i₁) = 1 := by
      intro a; unfold t12_sign; cases a i₁ <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [h, ↓reduceIte]
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun a => Function.update a i₁ (!(a i₁))
    have hflip_inv : ∀ a, flip (flip a) = a := by
      intro a; ext k
      by_cases hk : k = i₁
      · subst hk; simp [flip]
      · simp [flip, hk]
    have hflip_neg : ∀ a, t12_sign (flip a i₁) * t12_sign (flip a i₂) =
        -(t12_sign (a i₁) * t12_sign (a i₂)) := by
      intro a
      have h1 : flip a i₁ = !(a i₁) := by simp [flip]
      have h2 : flip a i₂ = a i₂ := by simp [flip, Ne.symm h]
      rw [h1, h2]
      unfold t12_sign
      cases a i₁ <;> cases a i₂ <;> norm_num
    have hsum_eq : (∑ a : Fin n → Bool, t12_sign (a i₁) * t12_sign (a i₂)) =
        ∑ a : Fin n → Bool, t12_sign (flip a i₁) * t12_sign (flip a i₂) :=
      Fintype.sum_equiv ⟨flip, flip, hflip_inv, hflip_inv⟩ _ _ (fun a => by simp [hflip_inv])
    have hsum_neg : (∑ a : Fin n → Bool, t12_sign (flip a i₁) * t12_sign (flip a i₂)) =
        -(∑ a : Fin n → Bool, t12_sign (a i₁) * t12_sign (a i₂)) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith

private lemma t12_frobenius_sign_support (n : ℕ) (T : Fin n → Fin n → ℝ) (_hn : 1 ≤ n) :
    ∃ a b : Fin n → ℝ, (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ j, b j = 1 ∨ b j = -1) ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i * T i j * b j := by
  let val : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a b =>
    ∑ i : Fin n, ∑ j : Fin n, t12_sign (a i) * T i j * t12_sign (b j)
  have hsum_sq : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (val a b) ^ 2) =
      ((2 : ℝ) ^ n) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2) := by
    have hexp : ∀ a b, (val a b) ^ 2 =
        ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
          (T i₁ j₁ * T i₂ j₂) * (t12_sign (a i₁) * t12_sign (a i₂)) *
            (t12_sign (b j₁) * t12_sign (b j₂)) := by
      intro a b
      dsimp only [val]
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j₂ _
      ring
    simp_rw [hexp]
    -- Push the sums over a and b inside
    have hinner_b : ∀ a : Fin n → Bool,
        (∑ b : Fin n → Bool, ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
          (T i₁ j₁ * T i₂ j₂) * (t12_sign (a i₁) * t12_sign (a i₂)) *
            (t12_sign (b j₁) * t12_sign (b j₂))) =
        ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n,
          ((2 : ℝ) ^ n) * (T i₁ j₁ * T i₂ j₁) * (t12_sign (a i₁) * t12_sign (a i₂)) := by
      intro a
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i₂ _
      rw [Finset.sum_comm]
      have hterm : ∀ j₂ : Fin n,
          (∑ b : Fin n → Bool, (T i₁ j₁ * T i₂ j₂) * (t12_sign (a i₁) * t12_sign (a i₂)) *
            (t12_sign (b j₁) * t12_sign (b j₂))) =
          if j₁ = j₂ then ((2 : ℝ) ^ n) * (T i₁ j₁ * T i₂ j₁) *
            (t12_sign (a i₁) * t12_sign (a i₂)) else 0 := by
        intro j₂
        rw [← Finset.mul_sum, t12_sum_sign_mul j₁ j₂]
        split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ j₁]
      simp
    simp_rw [hinner_b]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₁ _
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.sum_comm]
    have hterm : ∀ i₂ : Fin n,
        (∑ a : Fin n → Bool, ((2 : ℝ) ^ n) * (T i₁ j₁ * T i₂ j₁) *
          (t12_sign (a i₁) * t12_sign (a i₂))) =
        if i₁ = i₂ then ((2 : ℝ) ^ n) ^ 2 * (T i₁ j₁) ^ 2 else 0 := by
      intro i₂
      rw [← Finset.mul_sum, t12_sum_sign_mul i₁ i₂]
      split_ifs with hi
      · subst hi; ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ i₁]
    simp
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  have hex : ∃ p : (Fin n → Bool) × (Fin n → Bool),
      ∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2 ≤ (val p.1 p.2) ^ 2 := by
    by_contra hno
    push Not at hno
    have hlt : (∑ p : (Fin n → Bool) × (Fin n → Bool), (val p.1 p.2) ^ 2) <
        ∑ _p : (Fin n → Bool) × (Fin n → Bool), (∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro p _; exact hno p
    rw [Fintype.sum_prod_type, hsum_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
    linarith
  rcases hex with ⟨⟨a0, b0⟩, hab⟩
  by_cases hpos : 0 ≤ val a0 b0
  · refine ⟨fun i => t12_sign (a0 i), fun j => t12_sign (b0 j), ?_, ?_, ?_⟩
    · intro i; cases h : a0 i <;> simp [t12_sign, h]
    · intro j; cases h : b0 j <;> simp [t12_sign, h]
    · exact Real.sqrt_le_iff.mpr ⟨hpos, hab⟩
  · push Not at hpos
    refine ⟨fun i => -t12_sign (a0 i), fun j => t12_sign (b0 j), ?_, ?_, ?_⟩
    · intro i; cases h : a0 i <;> simp [t12_sign, h]
    · intro j; cases h : b0 j <;> simp [t12_sign, h]
    · have hneg : (∑ i : Fin n, ∑ j : Fin n, (-t12_sign (a0 i)) * T i j * t12_sign (b0 j)) =
          -(val a0 b0) := by
        dsimp only [val]
        simp_rw [neg_mul, Finset.sum_neg_distrib]
      rw [hneg]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by linarith [show (-(val a0 b0)) ^ 2 = (val a0 b0) ^ 2 by ring]⟩

private lemma t12_elevMap_mono_R (b R₁ R₂ : ℝ) (hb : 0 < b) (hR₁ : 0 < R₁) (hlt : R₁ < R₂) :
    elevMap b R₁ < elevMap b R₂ := by
  unfold elevMap
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hpos : 0 < b * (1 / 2 + b) := by positivity
  nlinarith

private lemma t12_elevMap_mono_b (b₁ b₂ R : ℝ) (hb₁ : 0 < b₁) (hlt : b₁ < b₂) (hR : 1 / 2 < R) :
    elevMap b₁ R < elevMap b₂ R := by
  unfold elevMap
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hpos : 0 < R * (R - 1 / 2) := by nlinarith
  nlinarith

theorem t12_qubit_certified_hierarchy_and_frobenius_ball :
    (∀ (n : ℕ) (T : Fin n → Fin n → ℝ), 1 ≤ n →
      ∃ a b : Fin n → ℝ, (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ j, b j = 1 ∨ b j = -1) ∧
        Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (T i j) ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, a i * T i j * b j) ∧
    ((6918 / 10000 : ℝ) * (996557 / 1000000) / (10008 / 10000) = 1149030221 / 1668000000 ∧
      R0_val < 1149030221 / 1668000000) ∧
    (elevMap bTet R0_val = R1_val ∧ (60428905 / 100000000 : ℝ) < R1_val ∧
      (61674569 / 100000000 : ℝ) < elevU R0_val ∧
      elevMap bTet R1_val = R2_val ∧ (56095466 / 100000000 : ℝ) < R2_val ∧
      (56765578 / 100000000 : ℝ) < elevU R1_val ∧
      (57519236 / 100000000 : ℝ) < elevU (elevU R0_val)) ∧
    ((58885518 / 100000000 : ℝ) < elevF R0_val ∧
      (54529738 / 100000000 : ℝ) < elevF (elevF R0_val) ∧
      elevU (elevF R0_val) = elevF (elevU R0_val) ∧
      (55816515 / 100000000 : ℝ) < elevU (elevF R0_val) ∧
      elevU (R0_val * Real.sqrt (2 / 3)) < 541494 / 1000000 ∧
      (541494 / 1000000 : ℝ) < 5451 / 10000 ∧
      (5451 / 10000 : ℝ) < elevF (elevF R0_val) ∧
      elevF (elevF R0_val) < R2_val ∧
      (1 / 2 : ℝ) < 5450 / 10000 ∧
      (5450 / 10000 : ℝ) < elevF (elevF (68745 / 100000))) := by
  have hrt3_lo : (1732050807 / 1000000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt3_hi : Real.sqrt 3 < (1732050808 / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrt6_lo : (2449489742 / 1000000000 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt6_hi : Real.sqrt 6 < (2449489743 / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbTr_lo : (11160254035 / 10000000000 : ℝ) < bTr := by unfold bTr; linarith
  have hbTr_hi : bTr < (1116025404 / 1000000000 : ℝ) := by unfold bTr; linarith
  have hbRed_lo : (6123724355 / 10000000000 : ℝ) < bRed := by unfold bRed; linarith
  have hbRed_hi : bRed < (6123724358 / 10000000000 : ℝ) := by unfold bRed; linarith
  have hR0_gt : (1 / 2 : ℝ) < R0_val := by unfold R0_val; norm_num
  have hR1_gt : (1 / 2 : ℝ) < R1_val := by unfold R1_val; norm_num
  have hUR0_gt : (61674569 / 100000000 : ℝ) < elevU R0_val := by
    unfold elevU
    have h1 := t12_elevMap_mono_b _ bTr R0_val (by norm_num) hbTr_lo hR0_gt
    have h2 : (61674569 / 100000000 : ℝ) < elevMap (11160254035 / 10000000000) R0_val := by
      unfold elevMap R0_val; norm_num
    linarith
  have hFR0_gt : (58885518 / 100000000 : ℝ) < elevF R0_val := by
    unfold elevF
    have h1 := t12_elevMap_mono_b _ bRed R0_val (by norm_num) hbRed_lo hR0_gt
    have h2 : (58885518 / 100000000 : ℝ) < elevMap (6123724355 / 10000000000) R0_val := by
      unfold elevMap R0_val; norm_num
    linarith
  have hFR0_gt' : (588855183 / 1000000000 : ℝ) < elevF R0_val := by
    unfold elevF
    have h1 := t12_elevMap_mono_b _ bRed R0_val (by norm_num) hbRed_lo hR0_gt
    have h2 : (588855183 / 1000000000 : ℝ) < elevMap (6123724355 / 10000000000) R0_val := by
      unfold elevMap R0_val; norm_num
    linarith
  have hFFR0_gt : (54529738 / 100000000 : ℝ) < elevF (elevF R0_val) := by
    have h1 := t12_elevMap_mono_R bRed _ (elevF R0_val) (by linarith) (by norm_num) hFR0_gt'
    have h2 := t12_elevMap_mono_b _ bRed (588855183 / 1000000000) (by norm_num) hbRed_lo (by norm_num)
    have h3 : (54529738 / 100000000 : ℝ) <
        elevMap (6123724355 / 10000000000) (588855183 / 1000000000) := by
      unfold elevMap; norm_num
    show (54529738 / 100000000 : ℝ) < elevMap bRed (elevF R0_val)
    linarith
  refine ⟨t12_frobenius_sign_support, ?_, ?_, ?_⟩
  · -- Part 2: exact rational visibility certificate > R_0
    unfold R0_val; norm_num
  · -- Part 3: Theorem 1.4 hierarchy
    refine ⟨?_, ?_, hUR0_gt, ?_, ?_, ?_, ?_⟩
    · unfold elevMap bTet R0_val R1_val; norm_num
    · unfold R1_val; norm_num
    · unfold elevMap bTet R1_val R2_val; norm_num
    · unfold R2_val; norm_num
    · unfold elevU
      have h1 := t12_elevMap_mono_b _ bTr R1_val (by norm_num) hbTr_lo hR1_gt
      have h2 : (56765578 / 100000000 : ℝ) < elevMap (11160254035 / 10000000000) R1_val := by
        unfold elevMap R1_val; norm_num
      linarith
    · have h1 := t12_elevMap_mono_R bTr _ (elevU R0_val) (by linarith) (by norm_num) hUR0_gt
      have h2 := t12_elevMap_mono_b _ bTr (61674569 / 100000000) (by norm_num) hbTr_lo (by norm_num)
      have h3 : (57519236 / 100000000 : ℝ) <
          elevMap (11160254035 / 10000000000) (61674569 / 100000000) := by
        unfold elevMap; norm_num
      show (57519236 / 100000000 : ℝ) < elevMap bTr (elevU R0_val)
      linarith
  · -- Part 4: reduced-triangle benchmarks and ceiling separation
    refine ⟨hFR0_gt, hFFR0_gt, ?_, ?_, ?_, by norm_num, by linarith, ?_, by norm_num, ?_⟩
    · -- Commutativity U(F(R0)) = F(U(R0))
      unfold elevU elevF elevMap
      have hR0_pos : 0 < R0_val := by unfold R0_val; norm_num
      have hbT : 0 < bTr := by linarith
      have hbR : 0 < bRed := by linarith
      have hd1 : R0_val + bRed ≠ 0 := by linarith
      have hd2 : R0_val + bTr ≠ 0 := by linarith
      have hd3 : R0_val * (1 / 2 + bRed) / (R0_val + bRed) + bTr ≠ 0 := by
        have : 0 < R0_val * (1 / 2 + bRed) / (R0_val + bRed) + bTr := by positivity
        exact ne_of_gt this
      have hd4 : R0_val * (1 / 2 + bTr) / (R0_val + bTr) + bRed ≠ 0 := by
        have : 0 < R0_val * (1 / 2 + bTr) / (R0_val + bTr) + bRed := by positivity
        exact ne_of_gt this
      field_simp [hd1, hd2, hd3, hd4]; ring
    · -- U(F(R0)) > 0.55816515
      have h1 := t12_elevMap_mono_R bTr _ (elevF R0_val) (by linarith) (by norm_num) hFR0_gt
      have h2 := t12_elevMap_mono_b _ bTr (58885518 / 100000000) (by norm_num) hbTr_lo (by norm_num)
      have h3 : (55816515 / 100000000 : ℝ) <
          elevMap (11160254035 / 10000000000) (58885518 / 100000000) := by
        unfold elevMap; norm_num
      show (55816515 / 100000000 : ℝ) < elevMap bTr (elevF R0_val)
      linarith
    · -- U(R0 * √(2/3)) < 0.541494
      have hrt23 : Real.sqrt (2 / 3) < 816497 / 1000000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have harg_lt : R0_val * Real.sqrt (2 / 3) < 562404 / 1000000 := by
        unfold R0_val; nlinarith
      have harg_pos : 0 < R0_val * Real.sqrt (2 / 3) := by
        unfold R0_val; positivity
      have h1 := t12_elevMap_mono_R bTr _ _ (by linarith) harg_pos harg_lt
      have h2 := t12_elevMap_mono_b bTr _ (562404 / 1000000) (by linarith) hbTr_hi (by norm_num)
      have h3 : elevMap (1116025404 / 1000000000) (562404 / 1000000) < 541494 / 1000000 := by
        unfold elevMap; norm_num
      show elevMap bTr (R0_val * Real.sqrt (2 / 3)) < 541494 / 1000000
      linarith
    · -- F(F(R0)) < R2_val
      have hFR0_lt : elevF R0_val < 59 / 100 := by
        unfold elevF
        have h1 := t12_elevMap_mono_b bRed _ R0_val (by linarith) hbRed_hi hR0_gt
        have h2 : elevMap (6123724358 / 10000000000) R0_val < 59 / 100 := by
          unfold elevMap R0_val; norm_num
        linarith
      have h1 := t12_elevMap_mono_R bRed (elevF R0_val) (59 / 100) (by linarith) (by linarith) hFR0_lt
      have h2 := t12_elevMap_mono_b bRed _ (59 / 100) (by linarith) hbRed_hi (by norm_num)
      have h3 : elevMap (6123724358 / 10000000000) (59 / 100) < R2_val := by
        unfold elevMap R2_val; norm_num
      show elevMap bRed (elevF R0_val) < R2_val
      linarith
    · -- F(F(0.68745)) > 0.5450
      have hF68745 : (5883 / 10000 : ℝ) < elevF (68745 / 100000) := by
        unfold elevF
        have h1 := t12_elevMap_mono_b _ bRed (68745 / 100000) (by norm_num) hbRed_lo (by norm_num)
        have h2 : (5883 / 10000 : ℝ) < elevMap (6123724355 / 10000000000) (68745 / 100000) := by
          unfold elevMap; norm_num
        linarith
      have h1 := t12_elevMap_mono_R bRed _ (elevF (68745 / 100000)) (by linarith) (by norm_num) hF68745
      have h2 := t12_elevMap_mono_b _ bRed (5883 / 10000) (by norm_num) hbRed_lo (by norm_num)
      have h3 : (5450 / 10000 : ℝ) < elevMap (6123724355 / 10000000000) (5883 / 10000) := by
        unfold elevMap; norm_num
      show (5450 / 10000 : ℝ) < elevMap bRed (elevF (68745 / 100000))
      linarith

end WernerSteeringBell
