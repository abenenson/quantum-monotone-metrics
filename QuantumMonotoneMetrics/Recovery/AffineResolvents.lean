/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.ChannelMultiplicationOrder
import QuantumMonotoneMetrics.CoMetricContraction

/-! # Contraction for the affine resolvents of left and right multiplication -/

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace QuantumMonotoneMetrics

open PetzChannelMultiplicationOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The unnormalized denominator of the resolvent at parameter `s`. -/
def resolventDenominator (ρ : Mat ι) (s : ℝ) : Mat (ι × ι) :=
  leftMultiplication ρ + s • rightMultiplication ρ

/-- The resolvent denominator at a faithful matrix is positive definite
at nonnegative parameters. -/
theorem resolventDenominator_posDef {ρ : Mat ι} (hρ : ρ.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    (resolventDenominator ρ s).PosDef :=
  (leftMultiplication_posDef hρ).add_posSemidef
    ((rightMultiplication_posDef hρ).posSemidef.smul hs)

/-- A rectangular channel contracts the resolvent denominator in Löwner order. -/
theorem channel_resolventDenominator_le (Φ : CPTPMap ι κ ℂ) (ρ : Mat ι)
    (hρ : ρ.PosDef) (hτ : (Φ.map ρ).PosDef) {s : ℝ} (hs : 0 ≤ s) :
    Φ.map.toMatrix * resolventDenominator ρ s * Φ.map.toMatrixᴴ ≤
      resolventDenominator (Φ.map ρ) s := by
  have hleft := channel_leftMultiplication_le Φ ρ hρ hτ
  have hright : s • (Φ.map.toMatrix * rightMultiplication ρ * Φ.map.toMatrixᴴ) ≤
      s • rightMultiplication (Φ.map ρ) := by
    apply Matrix.le_iff.mpr
    rw [← smul_sub]
    exact (Matrix.le_iff.mp (channel_rightMultiplication_le Φ ρ hρ hτ)).smul hs
  simpa only [resolventDenominator, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul] using add_le_add hleft hright

/-- The difference of input and output real inverse quadratic lengths for one resolvent. -/
def resolventDeficit (Φ : CPTPMap ι κ ℂ) (ρ X : Mat ι) (s : ℝ) : ℝ :=
  (star (vectorize X) ⬝ᵥ ((resolventDenominator ρ s)⁻¹ *ᵥ vectorize X)).re -
    (star (vectorize (Φ.map X)) ⬝ᵥ
      ((resolventDenominator (Φ.map ρ) s)⁻¹ *ᵥ vectorize (Φ.map X))).re

/-- Every affine resolvent has a nonnegative deficit at faithful input and output. -/
theorem resolventDeficit_nonneg (Φ : CPTPMap ι κ ℂ) (ρ X : Mat ι)
    (hρ : ρ.PosDef) (hτ : (Φ.map ρ).PosDef) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ resolventDeficit Φ ρ X s := by
  unfold resolventDeficit
  apply sub_nonneg.mpr
  simpa only [toMatrix_vec] using PetzCoMetric.inverse_quadratic_le
    (resolventDenominator_posDef hρ hs) (resolventDenominator_posDef hτ hs)
    Φ.map.toMatrix (channel_resolventDenominator_le Φ ρ hρ hτ hs) (vectorize X)

end QuantumMonotoneMetrics
