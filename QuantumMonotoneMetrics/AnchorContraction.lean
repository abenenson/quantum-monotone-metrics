/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.AnchorDiagonal
import QuantumMonotoneMetrics.ResponseOrder

/-! # Rayleigh inequalities from the normalized scalar reservoir -/

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace PetzResponseOrder

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzReservoir PetzUnitaryCovariance PetzAnchorDiagonal

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem mulVec_eigen_coor (U : unitaryGroup α ℂ) (v : α → ℂ) :
    (U : Mat α) *ᵥ (star (U : Mat α) *ᵥ v) = v := by
  rw [mulVec_mulVec, show (U : Mat α) * star (U : Mat α) = 1 from Unitary.coe_mul_star_self U, one_mulVec]

private theorem conjugate_anchor_coor (U : unitaryGroup α ℂ) (v : α → ℂ) :
    conjugateTangent (extendUnitary U) (anchorTangent (star (U : Mat α) *ᵥ v)) =
      anchorTangent v := by
  apply Subtype.ext
  apply Subtype.ext
  change (extendUnitary U : Mat (α ⊕ Unit)) * anchorMatrix _ * star (extendUnitary U : Mat _) = _
  rw [conjugate_Uext_anchorMatrix, mulVec_eigen_coor]
  rfl

private theorem conjugate_reserved_coor (U : unitaryGroup α ℂ) (v : α → ℂ) :
    conjugateTangent (extendUnitary (extendUnitary U)) (reservedTangent (star (U : Mat α) *ᵥ v)) =
      reservedTangent v := by
  apply Subtype.ext
  apply Subtype.ext
  change (extendUnitary (extendUnitary U) : Mat ((α ⊕ Unit) ⊕ Unit)) * appendScalar (anchorMatrix _) 0 *
    star (extendUnitary (extendUnitary U) : Mat ((α ⊕ Unit) ⊕ Unit)) = _
  rw [conjugate_Uext_appendScalar, conjugate_Uext_anchorMatrix, mulVec_eigen_coor]
  rfl

/-- Contraction for the reservoir channel forces the inverse-response Rayleigh inequality
using the respective eigenbases of `A` and `B`. -/
theorem inverse_rayleigh_of_reservoir (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4)
    {A B : Mat α} (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B) (hne : A ≠ B)
    (s : ℝ) (hs : 0 < s)
    (p : Simplex ((α ⊕ Unit) ⊕ Unit)) (q : Simplex (α ⊕ Unit))
    (hp : ∀ i, p.p (.inl (.inl i)) = s * hA.isHermitian.eigenvalues i)
    (hp1 : p.p (.inl (.inr ())) = s)
    (hq : ∀ i, q.p (.inl i) = s * hB.isHermitian.eigenvalues i)
    (hq1 : q.p (.inr ()) = s)
    (hX : (conjugateState (extendUnitary (extendUnitary hA.isHermitian.eigenvectorUnitary))
      (diagonalFaithful p)).val = (s : ℂ) • appendScalar (appendScalar A 1) (B - A).trace)
    (hY : (conjugateState (extendUnitary hB.isHermitian.eigenvectorUnitary)
      (diagonalFaithful q)).val = (s : ℂ) • appendScalar B 1)
    (v : α → ℂ) :
    (star v ⬝ᵥ (cfc (fun t ↦ (response G t)⁻¹) B *ᵥ v)).re ≤
      (star v ⬝ᵥ (cfc (fun t ↦ (response G t)⁻¹) A *ᵥ v)).re := by
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  let X := conjugateState (extendUnitary (extendUnitary U)) (diagonalFaithful p)
  let Y := conjugateState (extendUnitary V) (diagonalFaithful q)
  obtain ⟨Φ, hXY, hv⟩ := exists_anchored_channel h hne (anchorMatrix v)
  have hXY' : Φ.map X.val = Y.val := by
    rw [show X.val = _ from hX, show Y.val = _ from hY, map_smul, hXY]
  have hpos : (Φ.map X.val).PosDef := hXY' ▸ Y.property.1
  have himage : mapFaithful Φ X hpos = Y := Subtype.ext hXY'
  have hvec : mapTangent Φ (reservedTangent v) = anchorTangent v := Subtype.ext (Subtype.ext hv)
  have hc := G.monotone Φ X (reservedTangent v) hpos
  rw [himage, hvec] at hc
  let a := star (U : Mat α) *ᵥ v
  let b := star (V : Mat α) *ᵥ v
  have hI := metric_unitary_sq G (extendUnitary (extendUnitary U)) (diagonalFaithful p)
    (reservedTangent a)
  have hO := metric_unitary_sq G (extendUnitary V) (diagonalFaithful q) (anchorTangent b)
  change G.g X _ _ = _ at hI
  change G.g Y _ _ = _ at hO
  rw [show conjugateTangent _ (reservedTangent a) = _ from conjugate_reserved_coor U v] at hI
  rw [show conjugateTangent _ (anchorTangent b) = _ from conjugate_anchor_coor V v] at hO
  rw [hI, hO, metric_anchorTangent_diagonal G hNorm q b s hs _ hB.eigenvalues_pos hq hq1,
    metric_reservedTangent_diagonal G hNorm p a s hs _ hA.eigenvalues_pos hp hp1] at hc
  have hc' := (mul_le_mul_iff_right₀ (div_pos (by norm_num : (0 : ℝ) < 2) hs)).mp hc
  rw [inverse_response_rayleigh _ hB, inverse_response_rayleigh _ hA]
  simpa only [response_of_pos G _ (hA.eigenvalues_pos _), response_of_pos G _ (hB.eigenvalues_pos _)]
    using hc'

end PetzResponseOrder
