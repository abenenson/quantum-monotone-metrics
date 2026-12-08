/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.FaithfulSpectators
import QuantumMonotoneMetrics.FlagPairSplitting
import QuantumMonotoneMetrics.PositiveRayScaling

/-!
# Reciprocal scaling of a marked pair of eigenvalues

A binary flag realizes each strict fraction of a marked pair in a larger faithful state.
Splitting a second time makes the squared-weight response additive along the ray.
Its positivity determines the response at every real fraction, including one.
-/

noncomputable section

namespace PetzPairCoefficientScaling

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzUnitaryCovariance PetzFaithfulSpectators PetzFlagPairSplitting

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

-- The other flag block always supplies a spectator, even for a two-level input.
omit [Fintype α] [DecidableEq α] in
private theorem otherBlock (b : Fin 2) (i j : α) :
    Nonempty (Spectator (b, i) (b, j)) := by
  fin_cases b
  · exact ⟨⟨(1, i), by simp⟩⟩
  · exact ⟨⟨(0, i), by simp⟩⟩

-- At one, the reference value is measured in the original state.
private def rayCoefficient (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) (s : ℝ) : ℝ :=
  if hs : 0 < s ∧ s < 1 then
    pairCoefficient G (flagSimplex p s hs.1 hs.2) (flagPairNe 0 hij)
  else pairCoefficient G p hij

private theorem rayCoefficient_pos (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) (s : ℝ) : 0 < rayCoefficient G p hij s := by
  unfold rayCoefficient
  split <;> exact metric_pair_pos _ _ _

-- Any realization of scale a+b has the sum of the squared-weight responses at a and b.
private theorem split_at_masses (G : MonotoneMetricFamily) (p : Simplex α) (q : Simplex β)
    {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1)
    (hi : q.p k = (a + b) * p.p i) (hj : q.p l = (a + b) * p.p j) :
    (a + b) ^ 2 * pairCoefficient G q hkl =
      a ^ 2 * rayCoefficient G p hij a + b ^ 2 * rayCoefficient G p hij b := by
  have hs : 0 < a + b := add_pos ha hb
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  let t := a / (a + b)
  have ht : 0 < t := div_pos ha hs
  have ht1 : t < 1 := (div_lt_one hs).2 (by linarith)
  have hta : t * (a + b) = a := div_mul_cancel₀ a hs.ne'
  have htb : (1 - t) * (a + b) = b := by rw [sub_mul, one_mul, hta]; ring
  have h₀ : pairCoefficient G (flagSimplex q t ht ht1) (flagPairNe 0 hkl) =
      rayCoefficient G p hij a := by
    rw [rayCoefficient, dite_eq_left ⟨ha, ha1⟩]
    apply metric_coefficient_eq_of_marked_masses G (flagPairNe 0 hkl) (flagPairNe 0 hij)
      (otherBlock 0 k l) (otherBlock 0 i j)
    · rw [flagSimplex_zero, flagSimplex_zero, hi, ← mul_assoc, hta]
    · rw [flagSimplex_zero, flagSimplex_zero, hj, ← mul_assoc, hta]
  have h₁ : pairCoefficient G (flagSimplex q t ht ht1) (flagPairNe 1 hkl) =
      rayCoefficient G p hij b := by
    rw [rayCoefficient, dite_eq_left ⟨hb, hb1⟩]
    apply metric_coefficient_eq_of_marked_masses G (flagPairNe 1 hkl) (flagPairNe 0 hij)
      (otherBlock 1 k l) (otherBlock 0 i j)
    · rw [flagSimplex_one, flagSimplex_zero, hi, ← mul_assoc, htb]
    · rw [flagSimplex_one, flagSimplex_zero, hj, ← mul_assoc, htb]
  rw [pairCoefficient_flag G q hkl t ht ht1, h₀, h₁]
  calc
    _ = (t * (a + b)) ^ 2 * rayCoefficient G p hij a +
        ((1 - t) * (a + b)) ^ 2 * rayCoefficient G p hij b := by ring
    _ = _ := by rw [hta, htb]

private theorem ray_additive (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) :
    (a + b) ^ 2 * rayCoefficient G p hij (a + b) =
      a ^ 2 * rayCoefficient G p hij a + b ^ 2 * rayCoefficient G p hij b := by
  rcases lt_or_eq_of_le hab with hstrict | htop
  · have hs := add_pos ha hb
    rw [rayCoefficient, dite_eq_left ⟨hs, hstrict⟩]
    exact split_at_masses G p (flagSimplex p (a + b) hs hstrict) hij (flagPairNe 0 hij)
      ha hb hab rfl rfl
  · rw [rayCoefficient, dite_eq_right (by simp [htop])]
    exact split_at_masses G p p hij hij ha hb hab (by simp [htop]) (by simp [htop])

/-- Scaling both marked populations by a positive fraction divides the pair coefficient by that
fraction, on any two finite alphabets. The comparison includes normalized two-level states. -/
theorem pairCoefficient_eq_div_of_scaled
    (G : MonotoneMetricFamily) (p : Simplex α) (q : Simplex β)
    {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hi : q.p k = s * p.p i) (hj : q.p l = s * p.p j) :
    pairCoefficient G q hkl = pairCoefficient G p hij / s := by
  let F (u : ℝ) := u ^ 2 * rayCoefficient G p hij u
  have hlinear := PetzPositiveRayScaling.eq_mul_of_nonneg_of_additive F
    (fun {u} _ _ ↦ mul_nonneg (sq_nonneg u) (rayCoefficient_pos G p hij u).le)
    (fun {_ _} ha hb hab ↦ ray_additive G p hij ha hb hab) hs hs1
  have h₁ : F 1 = pairCoefficient G p hij := by simp [F, rayCoefficient]
  rw [h₁] at hlinear
  have hh : 0 < s / 2 := by positivity
  have hsum : s / 2 + s / 2 = s := by ring
  have hbound : s / 2 + s / 2 ≤ 1 := by rwa [hsum]
  have hhalf := split_at_masses G p q hij hkl hh hh hbound (by rwa [hsum]) (by rwa [hsum])
  have hadd := ray_additive G p hij hh hh hbound
  rw [hsum] at hhalf hadd
  have henergy : s ^ 2 * pairCoefficient G q hkl = s * pairCoefficient G p hij :=
    (hhalf.trans hadd.symm).trans hlinear
  apply (eq_div_iff hs.ne').2
  apply (mul_left_cancel₀ hs.ne')
  calc
    s * (pairCoefficient G q hkl * s) = s ^ 2 * pairCoefficient G q hkl := by ring
    _ = _ := henergy

end PetzPairCoefficientScaling
