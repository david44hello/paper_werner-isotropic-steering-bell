-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WernerSteeringBell.Core.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Target 4 (`§3.4`, Lemma 3.2): Signed Clipping, Centered Signs, and Krivine Bounds

Proves `t04_clipping_repair_and_krivine_mixture`.
-/

@[expose] public section

namespace WernerSteeringBell

open scoped BigOperators

private lemma hasSum_sinh_odd (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) (Real.sinh x) := by
  have h1 : HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have h2 : HasSum (fun n : ℕ => (-x) ^ n / (Nat.factorial n : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  have hdiff : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (Nat.factorial n : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    have hsub := (h1.sub h2).div_const 2
    refine hsub.congr_fun ?_
    intro n; ring
  have hzero_even : ∀ k : ℕ, (x ^ (2 * k) - (-x) ^ (2 * k)) / (2 * (Nat.factorial (2 * k) : ℝ)) = 0 := by
    intro k
    rw [neg_pow, Even.neg_one_pow ⟨k, by ring⟩, one_mul, sub_self, zero_div]
  have hodd_val : ∀ k : ℕ,
      (x ^ (2 * k + 1) - (-x) ^ (2 * k + 1)) / (2 * (Nat.factorial (2 * k + 1) : ℝ)) =
        x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
    intro k
    rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]
    ring
  have h_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h; dsimp only at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k + 1) →
      (x ^ n - (-x) ^ n) / (2 * (Nat.factorial n : ℝ)) = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [← two_mul]; exact hzero_even k
    · exact False.elim (hn ⟨k, rfl⟩)
  have hcomp := (h_inj.hasSum_iff hsupp).mpr hdiff
  refine hcomp.congr_fun ?_
  intro k
  exact (hodd_val k).symm

private lemma sinh_strictMono_aux {a b : ℝ} (h : a < b) : Real.sinh a < Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr h
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma hasSum_sin_odd (x : ℝ) :
    HasSum (fun k : ℕ => ((-1 : ℝ) ^ k) * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (Real.sin x) := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using Real.hasSum_sin x

private lemma sinh_22_div_25_lt_one : Real.sinh (22 / 25 : ℝ) < 1 := by
  have hx0 : (0 : ℝ) ≤ 22 / 25 := by norm_num
  have hx1 : (22 / 25 : ℝ) ≤ 1 := by norm_num
  have hexp_ub : Real.exp (22 / 25 : ℝ) ≤
      (∑ m ∈ Finset.range 8, (22 / 25 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        (22 / 25 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) := by
    have h := Real.exp_bound' (x := (22 / 25 : ℝ)) (n := 8) hx0 hx1 (by norm_num)
    simpa using h
  have hnum : (∑ m ∈ Finset.range 8, (22 / 25 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
      (22 / 25 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) < 2414 / 1000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_lt : Real.exp (22 / 25 : ℝ) < 2414 / 1000 := lt_of_le_of_lt hexp_ub hnum
  have hexp_pos : 0 < Real.exp (22 / 25 : ℝ) := Real.exp_pos _
  rw [Real.sinh_eq, Real.exp_neg]
  have hsq : (Real.exp (22 / 25 : ℝ)) ^ 2 - 2 * Real.exp (22 / 25 : ℝ) - 1 < 0 := by
    nlinarith
  have hdiv : (Real.exp (22 / 25 : ℝ) - (Real.exp (22 / 25 : ℝ))⁻¹) / 2 < 1 := by
    have h1 : Real.exp (22 / 25 : ℝ) - (Real.exp (22 / 25 : ℝ))⁻¹ < 2 := by
      have hmul : (Real.exp (22 / 25 : ℝ) - (Real.exp (22 / 25 : ℝ))⁻¹) * Real.exp (22 / 25 : ℝ) <
          2 * Real.exp (22 / 25 : ℝ) := by
        have hid : (Real.exp (22 / 25 : ℝ) - (Real.exp (22 / 25 : ℝ))⁻¹) * Real.exp (22 / 25 : ℝ) =
            (Real.exp (22 / 25 : ℝ)) ^ 2 - 1 := by
          field_simp [hexp_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_right hmul hexp_pos.le
    linarith
  exact hdiv

theorem t04_clipping_repair_and_krivine_mixture :
    (∀ {ι : Type*} [Fintype ι] (ε : ℝ) (g b : ι → ℝ),
      0 < ε → ε < 1 →
      (∀ j, 0 ≤ g j) → (∑ j, g j) = 1 →
      (∀ j, 0 < b j) → (∑ j, b j) = 1 →
      (∀ j, 0 ≤ clippedProb ε g b j) ∧
      (∑ j, clippedProb ε g b j) = 1 ∧
      (∑ j, b j * normClipError ε g b j) = 0 ∧
      (∀ j, clippedProb ε g b j - signedExtrapolation ε (g j) (b j) =
        posPart (-(signedExtrapolation ε (g j) (b j))) -
        posPart (signedExtrapolation ε (g j) (b j)) *
          (totalNegMass ε g b / (1 + totalNegMass ε g b)))) ∧
    (∀ {ι : Type*} [Fintype ι] (a X : ι → ℝ),
      (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 → (∀ i, |X i| ≤ 1) →
      let Xbar := ∑ i, a i * X i
      (∀ i, 0 ≤ a i * (1 + (X i - Xbar) / 2) ∧ 0 ≤ a i * (1 - (X i - Xbar) / 2)) ∧
      (∑ i, a i * (1 + (X i - Xbar) / 2)) = 1 ∧
      (∑ i, a i * (1 - (X i - Xbar) / 2)) = 1) ∧
    (∀ (ε UA VB a b P μ M : ℝ),
      0 < UA → 0 < VB → |μ| ≤ VB →
      let Pclip := (1 + ε) * P - ε * a * b + a * b * (μ + M)
      let Psign := a * b * (1 - M / (8 * UA * VB))
      let Pmean := a * b * (1 - μ / VB)
      let W := 1 + 8 * UA * VB + VB
      (0 ≤ a * b → 0 ≤ Pmean) ∧
      Pclip + 8 * UA * VB * Psign + VB * Pmean =
        (1 + ε) * P + (8 * UA * VB + VB - ε) * (a * b) ∧
      (Pclip + 8 * UA * VB * Psign + VB * Pmean) / W =
        ((1 + ε) / W) * P + (1 - (1 + ε) / W) * (a * b)) ∧
    (∀ θK t : ℝ, 0 < θK → θK ≤ Real.pi / 2 → |t| ≤ 1 →
      (2 / Real.pi) * Real.arcsin (Real.sin (θK * t)) = (2 * θK / Real.pi) * t ∧
      HasSum (fun k : ℕ => θK ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) (Real.sinh θK) ∧
      HasSum (fun k : ℕ => ((-1 : ℝ) ^ k) * (θK * t) ^ (2 * k + 1) /
        (Nat.factorial (2 * k + 1) : ℝ)) (Real.sin (θK * t))) ∧
    Real.sinh (Real.pi / 4) < 1 ∧
    Real.sinh (7 * Real.pi / 25) < Real.sinh (22 / 25) ∧
    Real.sinh (22 / 25) < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ ε g b _hε0 _hε1 _hg_nn hg_sum hb_pos hb_sum
    have hZ_nn : 0 ≤ totalNegMass ε g b := by
      unfold totalNegMass posPart
      exact Finset.sum_nonneg (fun j _ => le_max_right _ _)
    have h1Z_pos : 0 < 1 + totalNegMass ε g b := by linarith
    have hq_sum : ∑ j, signedExtrapolation ε (g j) (b j) = 1 := by
      unfold signedExtrapolation
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg_sum, hb_sum]
      ring
    have hpos_sub_neg : ∀ x : ℝ, posPart x - posPart (-x) = x := by
      intro x; unfold posPart
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    have hpos_sum : ∑ j, posPart (signedExtrapolation ε (g j) (b j)) = 1 + totalNegMass ε g b := by
      have h1 : ∑ j, (posPart (signedExtrapolation ε (g j) (b j)) -
          posPart (-(signedExtrapolation ε (g j) (b j)))) = 1 := by
        simpa [hpos_sub_neg] using hq_sum
      rw [Finset.sum_sub_distrib] at h1
      unfold totalNegMass
      linarith
    have hc_nn : ∀ j, 0 ≤ clippedProb ε g b j := by
      intro j
      unfold clippedProb posPart
      exact div_nonneg (le_max_right _ _) h1Z_pos.le
    have hc_sum : ∑ j, clippedProb ε g b j = 1 := by
      unfold clippedProb
      rw [← Finset.sum_div, hpos_sum, div_self h1Z_pos.ne']
    have he_sum : ∑ j, b j * normClipError ε g b j = 0 := by
      have hterm : ∀ j, b j * normClipError ε g b j =
          clippedProb ε g b j - signedExtrapolation ε (g j) (b j) := by
        intro j; unfold normClipError
        field_simp [(hb_pos j).ne']
      simp_rw [hterm, Finset.sum_sub_distrib, hc_sum, hq_sum, sub_self]
    have hdecomp : ∀ j, clippedProb ε g b j - signedExtrapolation ε (g j) (b j) =
        posPart (-(signedExtrapolation ε (g j) (b j))) -
        posPart (signedExtrapolation ε (g j) (b j)) *
          (totalNegMass ε g b / (1 + totalNegMass ε g b)) := by
      intro j
      set q := signedExtrapolation ε (g j) (b j)
      set Z := totalNegMass ε g b
      have hq_id : q = posPart q - posPart (-q) := (hpos_sub_neg q).symm
      unfold clippedProb
      change posPart q / (1 + Z) - q = posPart (-q) - posPart q * (Z / (1 + Z))
      have hcalc : posPart q / (1 + Z) - (posPart q - posPart (-q)) =
          posPart (-q) - posPart q * (Z / (1 + Z)) := by
        field_simp [h1Z_pos.ne']; ring
      linarith [hq_id, hcalc]
    exact ⟨hc_nn, hc_sum, he_sum, hdecomp⟩
  · intro ι _ a X ha_nn ha_sum hX
    set Xbar := ∑ i, a i * X i
    have hXbar_abs : |Xbar| ≤ 1 := by
      calc
        |Xbar| ≤ ∑ i, |a i * X i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, a i * |X i| := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (ha_nn i)]
        _ ≤ ∑ i, a i * 1 := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hX i) (ha_nn i))
        _ = 1 := by simpa using ha_sum
    have hdiff_abs : ∀ i, |X i - Xbar| ≤ 2 := by
      intro i
      have h1 := abs_le.mp (hX i)
      have h2 := abs_le.mp hXbar_abs
      rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hd := abs_le.mp (hdiff_abs i)
      constructor
      · exact mul_nonneg (ha_nn i) (by linarith)
      · exact mul_nonneg (ha_nn i) (by linarith)
    · have h1 : ∀ i, a i * (1 + (X i - Xbar) / 2) = a i + (a i * X i - a i * Xbar) / 2 := by
        intro i; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ha_sum, one_mul]
      change 1 + (Xbar - Xbar) / 2 = 1
      ring
    · have h1 : ∀ i, a i * (1 - (X i - Xbar) / 2) = a i - (a i * X i - a i * Xbar) / 2 := by
        intro i; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ha_sum, one_mul]
      change 1 - (Xbar - Xbar) / 2 = 1
      ring
  · intro ε UA VB a b P μ M hUA hVB hμ
    have hW_pos : 0 < 1 + 8 * UA * VB + VB := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro hab
      have hμ_le : μ ≤ VB := (abs_le.mp hμ).2
      have h1 : 0 ≤ 1 - μ / VB := by
        rw [sub_nonneg, div_le_one hVB]; exact hμ_le
      exact mul_nonneg hab h1
    · field_simp [hUA.ne', hVB.ne']; ring
    · field_simp [hUA.ne', hVB.ne', hW_pos.ne']; ring
  · intro θK t hθ0 hθpi ht
    have harg : -(Real.pi / 2) ≤ θK * t ∧ θK * t ≤ Real.pi / 2 := by
      have ht' := abs_le.mp ht
      constructor <;> nlinarith
    refine ⟨?_, hasSum_sinh_odd θK, hasSum_sin_odd (θK * t)⟩
    rw [Real.arcsin_sin harg.1 harg.2]
    ring
  · have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlt : Real.pi / 4 < 22 / 25 := by linarith
    exact lt_trans (sinh_strictMono_aux hlt) sinh_22_div_25_lt_one
  · have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    exact sinh_strictMono_aux (by linarith)
  · exact sinh_22_div_25_lt_one

end WernerSteeringBell
