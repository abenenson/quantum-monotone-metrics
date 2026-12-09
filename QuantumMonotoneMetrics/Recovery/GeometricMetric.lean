/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.FaithfulRecovery
import QuantumMonotoneMetrics.CPTPMetricConverse
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # The Petz metric for the geometric response -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FaithfulRecovery

open QuantumMonotoneMetrics PetzPerspective PetzChannelMultiplicationOrder PetzMetricConverse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem cfc_sqrt (A : Mat ι) (hA : 0 ≤ A) :
    cfc Real.sqrt A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt _ hA, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

/-- The square-root response is operator monotone on positive-definite matrices. -/
theorem sqrt_operatorMonotone : PosOperatorMonotone Real.sqrt := by
  intro n _ _ A B hA hB hAB
  rw [cfc_sqrt A hA.posSemidef.nonneg, cfc_sqrt B hB.posSemidef.nonneg]
  exact CFC.sqrt_le_sqrt _ _ hAB

/-- The square-root response satisfies the symmetry condition for a Petz response. -/
theorem sqrt_symmetric (t : ℝ) (ht : 0 < t) :
    Real.sqrt t = t * Real.sqrt (1 / t) := by
  rw [one_div, Real.sqrt_inv]
  calc
    Real.sqrt t = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', mul_one]
    _ = t * (Real.sqrt t)⁻¹ := by rw [Real.mul_self_sqrt ht.le]

private theorem rightMultiplication_sqrt (σ : Mat ι) (hσ : σ.PosDef) :
    CFC.sqrt (rightMultiplication σ) = rightMultiplication (CFC.sqrt σ) := by
  let S := CFC.sqrt σ
  have hS : S.PosDef := (IsStrictlyPositive.sqrt σ hσ.isStrictlyPositive).posDef
  apply CFC.sqrt_unique _ (rightMultiplication_posDef hS).posSemidef.nonneg
  change ((1 : Mat ι) ⊗ₖ Sᵀ) * (1 ⊗ₖ Sᵀ) = 1 ⊗ₖ σᵀ
  rw [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul,
    show S * S = σ from CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]

private theorem rightMultiplication_inv (σ : Mat ι) :
    (rightMultiplication σ)⁻¹ = rightMultiplication σ⁻¹ := by
  simp only [rightMultiplication, inv_kronecker, inv_one, transpose_nonsing_inv]

/-- For the square-root response, the transfer matrix represents conjugation by `√σ`. -/
theorem geometric_responseMatrix (σ : Mat ι) (hσ : σ.PosDef) :
    responseMatrix Real.sqrt σ = CFC.sqrt σ ⊗ₖ (CFC.sqrt σ)ᵀ := by
  let S := CFC.sqrt σ
  let W := weight σ
  have hS : S.PosDef := (IsStrictlyPositive.sqrt σ hσ.isStrictlyPositive).posDef
  have hS₂ : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSW : W * S = 1 := weight_mul_sqrt hσ
  have hRootNonneg : 0 ≤ S ⊗ₖ Wᵀ := (hS.kronecker hS.inv.transpose).posSemidef.nonneg
  have hRootSquare :
      (S ⊗ₖ Wᵀ) * (S ⊗ₖ Wᵀ) =
          PetzPerspective.normalize (leftMultiplication σ) (rightMultiplication σ) := by
    rw [PetzPerspective.normalize, rightMultiplication_sqrt σ hσ, rightMultiplication_inv]
    change (S ⊗ₖ Wᵀ) * (S ⊗ₖ Wᵀ) = (1 ⊗ₖ Wᵀ) * (σ ⊗ₖ 1) * (1 ⊗ₖ Wᵀ)
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hS₂]
  have hN : 0 ≤ PetzPerspective.normalize (leftMultiplication σ) (rightMultiplication σ) := by
    rw [← hRootSquare]
    exact Commute.mul_nonneg hRootNonneg hRootNonneg (Commute.refl _)
  rw [responseMatrix, perspective, rightMultiplication_sqrt σ hσ, cfc_sqrt _ hN,
    CFC.sqrt_unique hRootSquare hRootNonneg]
  change (1 ⊗ₖ Sᵀ) * (S ⊗ₖ Wᵀ) * (1 ⊗ₖ Sᵀ) = S ⊗ₖ Sᵀ
  rw [← mul_kronecker_mul, ← transpose_mul, hSW, transpose_one, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

private theorem inverse_geometric_responseMatrix_vec (σ : Mat ι) (hσ : σ.PosDef)
    (X : Mat ι) : (responseMatrix Real.sqrt σ)⁻¹ *ᵥ vectorize X =
      vectorize (weight σ * X * weight σ) := by
  rw [geometric_responseMatrix σ hσ, inv_kronecker, ← transpose_nonsing_inv]
  change (weight σ ⊗ₖ (weight σ)ᵀ) *ᵥ vectorize X = _
  rw [show weight σ ⊗ₖ (weight σ)ᵀ = rightMultiplication (weight σ) *
      leftMultiplication (weight σ) by
    simp only [leftMultiplication, rightMultiplication, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mulVec_mulVec, leftMultiplication_vec, rightMultiplication_vec]

omit [DecidableEq ι] in
private theorem vectorize_inner (X Y : Mat ι) :
    star (vectorize X) ⬝ᵥ vectorize Y = (Xᴴ * Y).trace := by
  rw [star_vec_dotProduct_vec, ← trace_transpose, transpose_mul, transpose_transpose,
    conjTranspose_transpose, trace_mul_comm]
  rfl

/-- At Hermitian arguments the geometric-response Petz metric is the trace pairing. -/
theorem geometric_metricForm (σ : FaithfulDensity ι) (X Y : Tangent ι) :
    metricForm Real.sqrt σ X Y = geometricPairing σ.val X.val.val Y.val.val := by
  have hX : X.val.val.IsHermitian := X.val.property
  rw [metricForm_eval, inverse_geometric_responseMatrix_vec σ.val σ.property.1,
    vectorize_inner, hX.eq, geometricPairing]

/-- The bundled Petz channel is the adjoint for the square-root response on state tangents. -/
theorem geometric_metricForm_adjoint {κ : Type} [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι) (hτ : (Φ.map σ.val).PosDef)
    (X : Tangent ι) (Y : Tangent κ) :
    metricForm Real.sqrt σ X (mapTangent (recoveryChannel Φ σ.property.1 hτ) Y) =
      metricForm Real.sqrt (mapFaithful Φ σ hτ) (mapTangent Φ X) Y := by
  rw [geometric_metricForm, geometric_metricForm]
  exact geometricPairing_adjoint Φ σ.property.1 hτ X.val.val Y.val.val

/-- The geometric metric contracts under every rectangular CPTP channel at a faithful output. -/
theorem geometricPairing_monotone {κ : Type} [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι) (X : Mat ι) (hX : X.IsHermitian)
    (hτ : (Φ.map σ.val).PosDef) :
    geometricPairing (Φ.map σ.val) (Φ.map X) (Φ.map X) ≤ geometricPairing σ.val X X := by
  have hY := Φ.toPTPMap.toPMap.pos.IsHermitianPreserving hX
  have hpos : ∀ x > 0, 0 < Real.sqrt x := fun _ h ↦ Real.sqrt_pos.mpr h
  have hM := responseMatrix_posDef hpos σ.property.1
  have hN := responseMatrix_posDef hpos hτ
  have h := PetzCoMetric.inverse_quadratic_le hM hN Φ.map.toMatrix
    (channel_responseMatrix_le sqrt_operatorMonotone hpos sqrt_symmetric Φ σ hτ) (vectorize X)
  rw [toMatrix_vec, inverse_geometric_responseMatrix_vec _ hτ,
    inverse_geometric_responseMatrix_vec _ σ.property.1, vectorize_inner, vectorize_inner,
    hX.eq, hY.eq] at h
  exact h

end FaithfulRecovery
