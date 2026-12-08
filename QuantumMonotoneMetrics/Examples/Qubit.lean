/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Examples.Standard

/-! # Two metric lengths at the same faithful qubit state -/

noncomputable section

namespace PetzStandardMetrics

open QuantumMonotoneMetrics PetzClassification PetzFlagPairSplitting
open PetzUnitaryCovariance PetzHomogeneousPairKernel PetzBinaryPairAnchor PetzFullMetricFormula

private def qubitProbabilities := binarySimplex (3 / 4) (by norm_num) (by norm_num)

/-- The diagonal qubit state with eigenvalues `3/4` and `1/4`. -/
def exampleQubit : FaithfulDensity (Fin 2) := diagonalFaithful qubitProbabilities

/-- The Pauli X matrix as a traceless Hermitian tangent. -/
def pauliXTangent : Tangent (Fin 2) :=
  pairTangent (i := (0 : Fin 2)) (j := 1) (by decide) 1

/-- The Pauli X tangent does not commute with the example state. -/
theorem exampleQubit_not_commute_pauliX :
    ¬ Commute exampleQubit.val pauliXTangent.val.val := by
  intro h
  have he := congrArg (fun M : Mat (Fin 2) => M 0 1) h.eq
  change (diagonalMatrix qubitProbabilities.p * pauliXTangent.val.val) 0 1 =
    (pauliXTangent.val.val * diagonalMatrix qubitProbabilities.p) 0 1 at he
  norm_num [diagonalMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXTangent,
    pairTangent_val, Matrix.single_apply, qubitProbabilities, binarySimplex] at he

private theorem qubit_pair_length (G : NormalizedMetric) :
    G.val.g exampleQubit pauliXTangent pauliXTangent =
      8 / pairResponse G.val 3 (by norm_num) := by
  have hRatio : qubitProbabilities.p 0 / qubitProbabilities.p 1 = 3 := by
    norm_num [qubitProbabilities, binarySimplex]
  have hMass : qubitProbabilities.p 1 = 1 / 4 := by
    norm_num [qubitProbabilities, binarySimplex]
  have hScale : (diagonalRestriction G.val).uniformScalar 2 (by decide) = 1 := by
    rw [uniformScalar_eq_binary, G.property]
    norm_num
  rw [exampleQubit, pauliXTangent, metric_pair_eq_pairKernel, pairKernel_eq_fisherScale_div_response,
    hScale, pairResponse_congr G.val _ (by norm_num) hRatio, hMass, div_mul_eq_div_div]
  norm_num

/-- At the same noncommuting tangent, SLD and harmonic squared lengths are `4` and `16/3`. -/
theorem exampleQubit_pauliX_lengths :
    buresMetric.val.g exampleQubit pauliXTangent pauliXTangent = 4 ∧
    harmonicMetric.val.g exampleQubit pauliXTangent pauliXTangent = 16 / 3 := by
  rw [qubit_pair_length, qubit_pair_length, buresMetric_pairResponse, harmonicMetric_pairResponse]
  norm_num

end PetzStandardMetrics
