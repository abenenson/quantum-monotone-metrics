/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.AnchorContraction
import QuantumMonotoneMetrics.AnchorStates

/-!
# Necessity of operator monotonicity for finite quantum state metrics

For every nonzero positive semidefinite gap, a scalar reservoir adds that gap
to the system while preserving its tangent coherences with a reference level.
Its contraction gives inverse response inequalities on arbitrary vectors.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace PetzResponseOrder

open QuantumMonotoneMetrics PetzReservoir

/-- The response recovered from a normalized CPTP-contractive quantum metric is operator
monotone on all positive-definite finite matrices. -/
theorem response_operatorMonotone (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4) :
    PetzPerspective.PosOperatorMonotone (response G) := by
  intro α _ _ A B hA hB h
  by_cases he : A = B
  · rw [he]
  apply cfc_le_of_inverse_rayleigh (response_pos G) hA hB
  exact inverse_rayleigh_of_reservoir G hNorm hA hB h he (normalScale B)
    (normalScale_pos hB) (reservedSimplex hA hB h he) (anchorSimplex hB)
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
    (reservedSimplex_conjugateState_val hA hB h he) (anchorSimplex_conjugateState_val hB)

end PetzResponseOrder
