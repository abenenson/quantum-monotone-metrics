/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Scaling of a nonnegative additive function on a positive unit interval

Additivity on the positive unit interval gives the value at positive rational arguments.
Nonnegativity gives monotonicity on that interval, so rational bounds determine every value.

## Main result

* `eq_mul_of_nonneg_of_additive` gives the value in terms of the value at one.
-/

namespace PetzPositiveRayScaling

private theorem map_nat_mul (F : ℝ → ℝ)
    (hadd : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b ≤ 1 → F (a + b) = F a + F b)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < n → (n : ℝ) * t ≤ 1 → F ((n : ℝ) * t) = (n : ℝ) * F t := by
  induction n with
  | zero => exact fun hn ↦ (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    intro _ hbound
    by_cases hn : n = 0
    · subst n
      simp
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hmul : 0 < (n : ℝ) * t := mul_pos (by exact_mod_cast hnpos) ht
    simp only [Nat.cast_succ, add_mul, one_mul] at hbound ⊢
    have hsub : (n : ℝ) * t ≤ 1 := by linarith
    rw [hadd hmul ht hbound, ih hnpos hsub]

private theorem map_rat (F : ℝ → ℝ)
    (hadd : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b ≤ 1 → F (a + b) = F a + F b)
    (q : ℚ) (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) : F q = (q : ℝ) * F 1 := by
  have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq)
  have hnumNat : 0 < q.num.toNat := by omega
  have hnumCast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  let t : ℝ := 1 / (q.den : ℝ)
  have ht : 0 < t := one_div_pos.mpr hden
  have hdt : (q.den : ℝ) * t = 1 := mul_one_div_cancel hden.ne'
  have hbase := map_nat_mul F hadd ht q.den q.den_pos hdt.le
  rw [hdt] at hbase
  have hstep : F t = t * F 1 := by
    rw [hbase, ← mul_assoc, mul_comm t (q.den : ℝ), hdt, one_mul]
  have hqrep : (q : ℝ) = (q.num.toNat : ℝ) * t := by
    simp [Rat.cast_def, hnumCast, t, div_eq_mul_inv]
  have hqbound : (q.num.toNat : ℝ) * t ≤ 1 := hqrep ▸ hq1
  calc
    F q = F ((q.num.toNat : ℝ) * t) := congrArg F hqrep
    _ = (q.num.toNat : ℝ) * F t := map_nat_mul F hadd ht q.num.toNat hnumNat hqbound
    _ = (q : ℝ) * F 1 := by rw [hstep, ← mul_assoc, ← hqrep]

/-- A nonnegative function additive within the positive unit interval equals `s * F 1` there. -/
theorem eq_mul_of_nonneg_of_additive (F : ℝ → ℝ)
    (hnonneg : ∀ ⦃s : ℝ⦄, 0 < s → s ≤ 1 → 0 ≤ F s)
    (hadd : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b ≤ 1 → F (a + b) = F a + F b)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : F s = s * F 1 := by
  have hmono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) : F a ≤ F b := by
    rcases lt_or_eq_of_le hab with hab' | rfl
    · have hdiff : 0 < b - a := sub_pos.mpr hab'
      have hsum : a + (b - a) = b := by linarith
      have ha' := hadd ha hdiff (hsum.symm ▸ hb : a + (b - a) ≤ 1)
      have hdiff' := hnonneg hdiff (by linarith : b - a ≤ 1)
      rw [hsum] at ha'
      linarith
    · exact le_rfl
  by_cases hendpoint : s = 1
  · simp [hendpoint]
  have hs1' : s < 1 := lt_of_le_of_ne hs1 hendpoint
  have hF1 := hnonneg zero_lt_one le_rfl
  by_cases hzero : F 1 = 0
  · have hFs : F s = 0 := le_antisymm (hzero ▸ hmono hs hs1 le_rfl) (hnonneg hs hs1)
    simp [hFs, hzero]
  have hpos : 0 < F 1 := lt_of_le_of_ne hF1 (Ne.symm hzero)
  apply le_antisymm
  · by_contra! hlt
    have hlt' : s < F s / F 1 := (lt_div_iff₀ hpos).mpr hlt
    obtain ⟨q, hqL, hqR⟩ := exists_rat_btwn (lt_min hlt' hs1')
    have hq : 0 < (q : ℝ) := hs.trans hqL
    have hq1 : (q : ℝ) ≤ 1 := hqR.le.trans (min_le_right _ _)
    have hF := hmono hs hqL.le hq1
    rw [map_rat F hadd q hq hq1] at hF
    exact ((lt_div_iff₀ hpos).mp (hqR.trans_le (min_le_left _ _))).not_ge hF
  · by_contra! hlt
    have hlt' : F s / F 1 < s := (div_lt_iff₀ hpos).mpr hlt
    obtain ⟨q, hqL, hqR⟩ := exists_rat_btwn hlt'
    have hq : 0 < (q : ℝ) := (div_nonneg (hnonneg hs hs1) hpos.le).trans_lt hqL
    have hq1 : (q : ℝ) ≤ 1 := hqR.le.trans hs1
    have hF := hmono hq hqR.le hs1
    rw [map_rat F hadd q hq hq1] at hF
    exact ((div_lt_iff₀ hpos).mp hqL).not_ge hF

end PetzPositiveRayScaling
