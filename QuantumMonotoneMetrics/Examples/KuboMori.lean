/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Classification
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Kubo–Mori metric

The logarithmic mean response is the integral of the operator-monotone power responses
over exponents from zero to one. The normalized quantum Petz correspondence therefore
gives its faithful-state metric and contraction under rectangular CPTP maps.
-/

noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace PetzKuboMori

open PetzClassification PetzPerspective PetzHomogeneousPairKernel

/-- The Kubo–Mori response, represented on positive ratios by the average of real powers. -/
def kuboMori : ℝ → ℝ :=
  extendResponse fun t ↦ ∫ s in (0 : ℝ)..1, t.val ^ s

/-- On every positive ratio the Kubo–Mori response is the integral of the power responses. -/
theorem kuboMori_eq_integral {t : ℝ} (ht : 0 < t) :
    kuboMori t = ∫ s in (0 : ℝ)..1, t ^ s :=
  extendResponse_of_pos _ _ ht

/-- The value at one is the continuous logarithmic-mean value one. -/
@[simp] theorem kuboMori_one : kuboMori 1 = 1 := by
  rw [kuboMori_eq_integral zero_lt_one]
  simp

/-- Away from one the response is the classical logarithmic mean of a ratio and one. -/
theorem kuboMori_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    kuboMori t = (t - 1) / Real.log t := by
  have hlog := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  rw [kuboMori_eq_integral ht]
  simp_rw [Real.rpow_def_of_pos ht]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hlog, integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, Real.exp_log ht, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- The Kubo–Mori response is positive at every positive ratio. -/
theorem kuboMori_pos {t : ℝ} (ht : 0 < t) : 0 < kuboMori t := by
  rw [kuboMori_eq_integral ht]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((Real.continuous_const_rpow ht.ne').intervalIntegrable _ _)
    (Real.rpow_pos_of_pos ht) zero_lt_one

/-- The Kubo–Mori response satisfies the reciprocal symmetry required by the metric. -/
theorem kuboMori_symmetric {t : ℝ} (ht : 0 < t) :
    kuboMori t = t * kuboMori (1 / t) := by
  by_cases h : t = 1
  · simp [h]
  have hinv : 1 / t ≠ 1 := by
    intro h'
    apply h
    simpa only [one_mul] using ((div_eq_iff ht.ne').mp h').symm
  rw [kuboMori_of_ne_one ht h, kuboMori_of_ne_one (one_div_pos.mpr ht) hinv,
    one_div, Real.log_inv]
  field_simp [ht.ne', Real.log_ne_zero_of_pos_of_ne_one ht h]
  ring

section MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem cfc_eq_spectral_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    let U := (hA.eigenvectorUnitary : Matrix n n ℂ)
    cfc f A = ∑ i, f (hA.eigenvalues i) • (U * Matrix.single i i 1 * star U) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change U * diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) * star U = _
  rw [← Matrix.sum_single_eq_diagonal, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (Matrix.single i i (f (hA.eigenvalues i) : ℂ)) =
      f (hA.eigenvalues i) • (Matrix.single i i 1 : Matrix n n ℂ) := by
    rw [Matrix.smul_single, Complex.real_smul, mul_one]
  rw [hi, Matrix.mul_smul, Matrix.smul_mul]

private theorem cfc_power_continuous {A : Matrix n n ℂ} (hA : A.PosDef) :
    Continuous (fun s : ℝ ↦ A ^ s) := by
  simp_rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, cfc_eq_spectral_sum hA.isHermitian]
  exact continuous_finsetSum _ fun i _ ↦
    (Real.continuous_const_rpow (hA.eigenvalues_pos i).ne').smul continuous_const

/-- The matrix response is the interval integral of the ordered positive matrix powers. -/
theorem cfc_kuboMori_eq_integral {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc kuboMori A = ∫ s in (0 : ℝ)..1, A ^ s := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let P (i : n) := U * Matrix.single i i 1 * star U
  have hpow (s : ℝ) :
      A ^ s = ∑ i, (hA.isHermitian.eigenvalues i) ^ s • P i := by
    rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, cfc_eq_spectral_sum hA.isHermitian]
  simp_rw [hpow]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_smul_const, cfc_eq_spectral_sum hA.isHermitian,
      kuboMori_eq_integral (hA.eigenvalues_pos _), P, U]
  · intro i _
    exact ((Real.continuous_const_rpow (hA.eigenvalues_pos i).ne').smul
      continuous_const).intervalIntegrable _ _

/-- Integrating Löwner–Heinz monotonicity gives matrix monotonicity for the Kubo–Mori response. -/
theorem kuboMori_operatorMonotone : PosOperatorMonotone kuboMori := by
  intro ι _ _ A B hA hB hAB
  rw [cfc_kuboMori_eq_integral hA, cfc_kuboMori_eq_integral hB,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_mono_ae
    ((cfc_power_continuous hA).intervalIntegrable 0 1).1
    ((cfc_power_continuous hB).intervalIntegrable 0 1).1 ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    CFC.rpow_le_rpow ⟨hs.1.le, hs.2⟩ hAB

end MatrixOrder

/-- The Kubo–Mori function as a normalized response in the Petz correspondence. -/
def kuboMoriResponse : NormalizedResponse where
  toFun t := ∫ s in (0 : ℝ)..1, t.val ^ s
  positive t := kuboMori_eq_integral t.property ▸ kuboMori_pos t.property
  symmetric t := by
    rw [← kuboMori_eq_integral t.property, ← kuboMori_eq_integral (one_div_pos.mpr t.property)]
    exact kuboMori_symmetric t.property
  one := kuboMori_eq_integral zero_lt_one ▸ kuboMori_one
  operatorMonotone := kuboMori_operatorMonotone

/-- The binary-normalized Kubo–Mori metric on faithful finite quantum states. -/
def kuboMoriMetric : NormalizedMetric :=
  metricOfResponse kuboMoriResponse

/-- The normalized metric recovers the logarithmic-mean response at every positive ratio. -/
theorem kuboMoriMetric_pairResponse (t : ℝ) (ht : 0 < t) :
    pairResponse kuboMoriMetric.val t ht = kuboMori t :=
  (metricOfResponse_pairResponse kuboMoriResponse t ht).trans (kuboMori_eq_integral ht).symm

/-- The Petz correspondence sends the Kubo–Mori metric back to the Kubo–Mori response. -/
theorem kuboMoriMetric_roundTrip :
    normalizedMetricEquivResponse kuboMoriMetric = kuboMoriResponse :=
  normalizedMetricEquivResponse.apply_symm_apply kuboMoriResponse

end PetzKuboMori
