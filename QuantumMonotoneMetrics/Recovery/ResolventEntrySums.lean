/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import QuantumMonotoneMetrics.Recovery.ScalarResolventIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Positive eigenvalue kernels and finite-entry integration -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace QuantumMonotoneMetrics

section ScalarPairs

private theorem affine_resolvent_scale {x y : ℝ} (hy : 0 < y) (s : ℝ) :
    x + s * y = (x / y + s) * y := by
  rw [add_mul, div_mul_cancel₀ _ hy.ne']

/-- Integration at two positive eigenvalues yields the inverse logarithmic mean. -/
theorem bkm_resolvent_pair_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun s : ℝ ↦ ((1 + s) * (x + s * y))⁻¹) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, ((1 + s) * (x + s * y))⁻¹) =
        if x = y then y⁻¹ else (Real.log x - Real.log y) / (x - y) := by
  have hscale (s : ℝ) :
      ((1 + s) * (x + s * y))⁻¹ = y⁻¹ * ((1 + s) * (x / y + s))⁻¹ := by
    rw [affine_resolvent_scale hy s, ← mul_assoc, mul_inv_rev]
  have hnormalized := bkm_resolvent_integral (div_pos hx hy)
  simp_rw [hscale]
  refine ⟨hnormalized.1.const_mul _, ?_⟩
  rw [integral_const_mul, hnormalized.2]
  have hratio : x / y = 1 ↔ x = y := by rw [div_eq_iff hy.ne', one_mul]
  by_cases heq : x = y
  · rw [ite_eq_left (hratio.mpr heq), ite_eq_left heq, mul_one]
  · rw [ite_eq_right (fun h ↦ heq (hratio.mp h)), ite_eq_right heq, Real.log_div hx.ne' hy.ne']
    have hsub : x / y - 1 = (x - y) / y := by rw [sub_div, div_self hy.ne']
    rw [hsub]
    field_simp [hy.ne', sub_ne_zero.mpr heq]

/-- Integration at two positive eigenvalues yields the inverse geometric mean. -/
theorem geometric_resolvent_pair_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun s : ℝ ↦ (Real.pi * Real.sqrt s * (x + s * y))⁻¹) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, (Real.pi * Real.sqrt s * (x + s * y))⁻¹) =
        (Real.sqrt x * Real.sqrt y)⁻¹ := by
  have hscale (s : ℝ) :
      (Real.pi * Real.sqrt s * (x + s * y))⁻¹ =
        y⁻¹ * (Real.pi * Real.sqrt s * (x / y + s))⁻¹ := by
    rw [affine_resolvent_scale hy s, ← mul_assoc, mul_inv_rev]
  have hnormalized := geometric_resolvent_integral (div_pos hx hy)
  simp_rw [hscale]
  refine ⟨hnormalized.1.const_mul _, ?_⟩
  rw [integral_const_mul, hnormalized.2]
  have hroot : y * Real.sqrt (x / y) = Real.sqrt x * Real.sqrt y := by
    rw [Real.sqrt_div hx.le, ← mul_div_assoc, div_eq_iff (Real.sqrt_pos.2 hy).ne',
      mul_assoc, Real.mul_self_sqrt hy.le, mul_comm y]
  rw [← hroot, mul_inv_rev, mul_comm]

end ScalarPairs

section FiniteEntrySums

variable {ι : Type*} [Fintype ι]

/-- At positive diagonal eigenvalues, scalar inverse-response integral identities
integrate the affine-resolvent entry sum. The coefficients may have either sign. -/
theorem integrate_diagonal_resolvent_sum
    (f w : ℝ → ℝ)
    (hi : ∀ t > 0, IntegrableOn (fun s ↦ w s / (t + s)) (Ioi 0))
    (he : ∀ t > 0, (∫ s in Ioi 0, w s / (t + s)) = (f t)⁻¹)
    (eigenvalue : ι → ℝ) (hEigenvalue : ∀ i, 0 < eigenvalue i) (a : ι → ι → ℝ) :
    IntegrableOn (fun s ↦ w s * ∑ i, ∑ j, a i j / (eigenvalue i + s * eigenvalue j)) (Ioi 0) ∧
      (∫ s in Ioi 0, w s * ∑ i, ∑ j, a i j / (eigenvalue i + s * eigenvalue j)) =
        ∑ i, ∑ j, a i j / (eigenvalue j * f (eigenvalue i / eigenvalue j)) := by
  let c (i j : ι) := a i j / eigenvalue j
  let k (i j : ι) (s : ℝ) := c i j * (w s / (eigenvalue i / eigenvalue j + s))
  have hk (i j : ι) : IntegrableOn (k i j) (Ioi 0) :=
    (hi _ (div_pos (hEigenvalue i) (hEigenvalue j))).const_mul (c i j)
  have hinner (i : ι) : IntegrableOn (fun s ↦ ∑ j, k i j s) (Ioi 0) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hk i j
  have hsum : IntegrableOn (fun s ↦ ∑ i, ∑ j, k i j s) (Ioi 0) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hinner i
  have hfun : (fun s ↦ w s * ∑ i, ∑ j, a i j / (eigenvalue i + s * eigenvalue j)) =
      (fun s ↦ ∑ i, ∑ j, k i j s) := by
    funext s
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hscale : eigenvalue i + s * eigenvalue j =
        (eigenvalue i / eigenvalue j + s) * eigenvalue j := by
      rw [add_mul, div_mul_cancel₀ _ (hEigenvalue j).ne']
    rw [hscale]
    simp only [k, c, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfun]
  refine ⟨hsum, ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hinner i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hk i j)]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ s in Ioi 0, c i j * (w s / (eigenvalue i / eigenvalue j + s))) =
    a i j / (eigenvalue j * f (eigenvalue i / eigenvalue j))
  rw [integral_const_mul, he _ (div_pos (hEigenvalue i) (hEigenvalue j))]
  simp only [c, div_eq_mul_inv, mul_inv_rev]
  ring

end FiniteEntrySums

end QuantumMonotoneMetrics
