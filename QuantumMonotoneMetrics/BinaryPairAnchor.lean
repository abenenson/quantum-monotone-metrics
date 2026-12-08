/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.HomogeneousPairKernel
import QuantumMonotoneMetrics.FisherRestriction
import QuantumInfo.States.Pure.Qubit

/-!
# Binary normalization of the off-diagonal pair coefficient

The bundled Hadamard gate leaves the maximally mixed qubit fixed and sends the
binary diagonal tangent to the unit real off-diagonal pair. Unitary covariance
identifies their squared lengths at that state. Homogeneity then fixes the
kernel at unit masses and calibrates it by the same Fisher scale.
-/

noncomputable section

namespace PetzBinaryPairAnchor

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzFlagPairSplitting PetzUnitaryCovariance PetzHomogeneousPairKernel

private theorem binaryDifference_eq_Z : binaryDifference.val.val = Qubit.Z.val := by
  rw [binaryDifference_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Z]

private theorem unitPair_eq_X :
    (pairTangent (i := (0 : Fin 2)) (j := 1) (by decide) 1).val.val = Qubit.X.val := by
  rw [pairTangent_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.X]

/-- Conjugation by the bundled Hadamard gate fixes the maximally mixed qubit. -/
@[simp] theorem hadamard_binaryUniform : conjugateState Qubit.H binaryUniform = binaryUniform := by
  apply Subtype.ext
  change (CPTPMap.ofUnitary Qubit.H).map binaryUniform.val = binaryUniform.val
  rw [unitary_apply, binaryUniform_matrix, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Unitary.mul_star_self_of_mem Qubit.H.property]

/-- The bundled Hadamard gate sends the binary diagonal tangent to the unit real pair. -/
@[simp] theorem hadamard_binaryDifference : conjugateTangent Qubit.H binaryDifference =
    pairTangent (i := (0 : Fin 2)) (j := 1) (by decide) 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (CPTPMap.ofUnitary Qubit.H).map binaryDifference.val.val = _
  have h := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.val) Qubit.H_mul_Z_eq_X_mul_H
  change Qubit.H.val * Qubit.Z.val = Qubit.X.val * Qubit.H.val at h
  rw [unitary_apply, binaryDifference_eq_Z, unitPair_eq_X, h, mul_assoc,
    Unitary.mul_star_self_of_mem Qubit.H.property, mul_one]

/-- The unit off-diagonal pair and the binary diagonal tangent have the same squared length. -/
theorem pairCoefficient_eq_binaryDifference (G : MonotoneMetricFamily) :
    pairCoefficient G (Simplex.uniform (α := Fin 2)) (i := 0) (j := 1) (by decide) =
      G.g binaryUniform binaryDifference binaryDifference := by
  have h := metric_unitary_sq G Qubit.H binaryUniform binaryDifference
  rw [hadamard_binaryUniform, hadamard_binaryDifference] at h
  exact h

/-- The binary off-diagonal pair coefficient is four times the common Fisher scale. -/
theorem pairCoefficient_binaryUniform (G : MonotoneMetricFamily) :
    pairCoefficient G (Simplex.uniform (α := Fin 2)) (i := 0) (j := 1) (by decide) =
      4 * (diagonalRestriction G).uniformScalar 2 (by decide) := by
  rw [pairCoefficient_eq_binaryDifference, uniformScalar_eq_binary]
  ring

/-- The unit-mass kernel is twice the common Fisher scale. -/
theorem pairKernel_one_one (G : MonotoneMetricFamily) :
    pairKernel G 1 1 zero_lt_one zero_lt_one =
      2 * (diagonalRestriction G).uniformScalar 2 (by decide) := by
  have hCoeff :
      pairCoefficient G (Simplex.uniform (α := Fin 2)) (i := 0) (j := 1) (by decide) =
        pairKernel G (1 / 2) (1 / 2) (by norm_num) (by norm_num) := by
    simpa using pairCoefficient_eq_pairKernel G (Simplex.uniform (α := Fin 2))
      (i := 0) (j := 1) (by decide)
  have hScale : pairKernel G (1 / 2) (1 / 2) (by norm_num) (by norm_num) =
      pairKernel G 1 1 zero_lt_one zero_lt_one / (1 / 2) := by
    simpa only [mul_one] using pairKernel_scale G 1 1 zero_lt_one zero_lt_one (1 / 2) (by norm_num)
  linarith [pairCoefficient_binaryUniform G]

/-- The response formula for the pair kernel carries the common Fisher scale. -/
theorem pairKernel_eq_fisherScale_div_response (G : MonotoneMetricFamily)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairKernel G x y hx hy =
      (2 * (diagonalRestriction G).uniformScalar 2 (by decide)) /
        (y * pairResponse G (x / y) (div_pos hx hy)) := by
  rw [pairKernel_eq_pairResponse, pairKernel_one_one]

end PetzBinaryPairAnchor
