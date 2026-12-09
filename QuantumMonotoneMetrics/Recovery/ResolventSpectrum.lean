/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.AffineResolvents
import QuantumMonotoneMetrics.UnitaryCovariance
import QuantumMonotoneMetrics.CPTPMetricConverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Diagonalization of the affine resolvent quadratic form -/

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace QuantumMonotoneMetrics

open PetzChannelMultiplicationOrder PetzUnitaryCovariance PetzMetricConverse PetzPerspective

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inverse quadratic form of one affine resolvent. -/
def resolventQuadratic (ρ X : Mat ι) (s : ℝ) : ℝ :=
  (star (vectorize X) ⬝ᵥ ((resolventDenominator ρ s)⁻¹ *ᵥ vectorize X)).re

/-- Conjugation by a unitary preserves every affine resolvent quadratic form. -/
theorem resolventQuadratic_unitary (U : Matrix.unitaryGroup ι ℂ) (ρ : FaithfulDensity ι)
    (X : Tangent ι) {s : ℝ} (hs : 0 ≤ s) :
    resolventQuadratic (conjugateState U ρ).val (conjugateTangent U X).val.val s =
      resolventQuadratic ρ.val X.val.val s := by
  let τ := conjugateState U ρ
  let Y := conjugateTangent U X
  have hforward := resolventDeficit_nonneg (CPTPMap.ofUnitary U) ρ.val X.val.val
    ρ.property.1 (unitary_posDef U ρ) hs
  have hback := resolventDeficit_nonneg (CPTPMap.ofUnitary U⁻¹) τ.val Y.val.val
    τ.property.1 (unitary_posDef U⁻¹ τ) hs
  change 0 ≤ resolventQuadratic ρ.val X.val.val s - resolventQuadratic τ.val Y.val.val s at hforward
  change 0 ≤ resolventQuadratic τ.val Y.val.val s - resolventQuadratic
    (conjugateState U⁻¹ (conjugateState U ρ)).val
    (conjugateTangent U⁻¹ (conjugateTangent U X)).val.val s at hback
  rw [inverse_conjugateState, inverse_conjugateTangent] at hback
  exact le_antisymm (sub_nonneg.mp hforward) (sub_nonneg.mp hback)

/-- At a diagonal faithful density, the affine resolvent denominator is diagonal on matrix units. -/
theorem resolventDenominator_diagonal (p : CencovPetz.Simplex ι) (s : ℝ) :
    resolventDenominator (diagonalFaithful p).val s =
      diagonal (fun ij : ι × ι ↦ ((p.p ij.1 + s * p.p ij.2 : ℝ) : ℂ)) := by
  have hρ : (diagonalFaithful p).val = diagonal (fun i ↦ (p.p i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalFaithful, diagonalMatrix]
    · simp [diagonalFaithful, diagonalMatrix, h]
  have hL : leftMultiplication (diagonalFaithful p).val =
      diagonal (fun ij : ι × ι ↦ (p.p ij.1 : ℂ)) := by
    rw [leftMultiplication, hρ, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [mul_one]
  have hR : rightMultiplication (diagonalFaithful p).val =
      diagonal (fun ij : ι × ι ↦ (p.p ij.2 : ℂ)) := by
    rw [rightMultiplication, hρ, diagonal_transpose, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [one_mul]
  rw [resolventDenominator, hL, hR, ← diagonal_smul, diagonal_add]
  congr 1
  funext ij
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add]

/-- The diagonal resolvent quadratic form is the weighted sum over ordered matrix entries. -/
theorem resolventQuadratic_diagonal (p : CencovPetz.Simplex ι) (X : Mat ι) {s : ℝ} (hs : 0 ≤ s) :
    resolventQuadratic (diagonalFaithful p).val X s =
      ∑ i, ∑ j, (star (X i j) * X i j).re / (p.p i + s * p.p j) := by
  rw [resolventQuadratic, resolventDenominator_diagonal, inv_real_diagonal]
  · change Complex.reLm (star (vectorize X) ⬝ᵥ (diagonal _ *ᵥ vectorize X)) = _
    simp only [dotProduct, mulVec_diagonal, vectorize, Matrix.vec, transpose_apply,
      Pi.star_apply, map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hTerm (a : ℂ) (r : ℝ) :
        (star a * ((r⁻¹ : ℝ) * a)).re = (star a * a).re / r := by
      rw [mul_left_comm (star a), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, div_eq_mul_inv, mul_comm]
    exact hTerm _ _
  · intro ij
    exact (add_pos_of_pos_of_nonneg (p.pos ij.1) (mul_nonneg hs (p.pos ij.2).le)).ne'

end QuantumMonotoneMetrics
