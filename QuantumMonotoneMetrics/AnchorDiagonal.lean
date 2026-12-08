/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.FullMetricFormula
import QuantumMonotoneMetrics.AnchorBasis

/-!
# The metric length of a tangent supported on one column and row

The Petz matrix-entry formula adds the two reflected anchor terms. An unused
reservoir contributes zero because its row and column vanish in the tangent.
-/

noncomputable section

namespace PetzAnchorDiagonal

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzFullMetricFormula PetzHomogeneousPairKernel
open PetzReservoir

variable {α : Type} [Fintype α]

private theorem sum_anchorEntries (f : (α ⊕ Unit) → (α ⊕ Unit) → ℝ) (q : α → ℝ)
    (hSymm : ∀ i j, f i j = f j i)
    (hBody : ∀ i j, f (.inl i) (.inl j) = 0)
    (hAnchor : f (.inr ()) (.inr ()) = 0)
    (hEntry : ∀ i, f (.inl i) (.inr ()) = q i) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, q i := by
  have hLower (i : α) : f (.inr ()) (.inl i) = q i := (hSymm _ _).trans (hEntry i)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, hBody, hAnchor, hEntry, hLower,
    Finset.sum_const_zero, add_zero, zero_add, two_mul]

private theorem sum_reservoirEntries {ι : Type} [Fintype ι]
    (f : (ι ⊕ Unit) → (ι ⊕ Unit) → ℝ) (hSymm : ∀ i j, f i j = f j i)
    (hLeft : ∀ i, f (.inl i) (.inr ()) = 0) (hLast : f (.inr ()) (.inr ()) = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f (.inl i) (.inl j) := by
  have hLower (i : ι) : f (.inr ()) (.inl i) = 0 := (hSymm _ _).trans (hLeft i)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, hLeft, hLower, hLast,
    Finset.sum_const_zero, add_zero]

private theorem entry_of_scaled_masses (G : MonotoneMetricFamily) (p : Simplex α)
    (A : Tangent α) {i j : α} (z : ℂ) (hEntry : A.val.val i j = z)
    (s e : ℝ) (hs : 0 < s) (he : 0 < e) (hi : p.p i = s * e) (hj : p.p j = s) :
    metricEntryContribution G p A A i j = s⁻¹ * ((star z * z).re / pairResponse G e he) := by
  have hRatio : p.p i / p.p j = e := by rw [hi, hj, mul_div_cancel_left₀ _ hs.ne']
  have hResponse := pairResponse_congr G (div_pos (p.pos i) (p.pos j)) he hRatio
  unfold metricEntryContribution
  rw [hEntry, hResponse, hj, div_mul_eq_div_div_swap]
  ring

/-- A normalized Petz metric measures the anchored tangent by the inverse response at the
ratios of the body masses to the anchor mass. -/
theorem metric_anchorTangent_diagonal (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4)
    (p : Simplex (α ⊕ Unit)) (v : α → ℂ) (s : ℝ) (hs : 0 < s)
    (e : α → ℝ) (he : ∀ i, 0 < e i)
    (hBody : ∀ i, p.p (.inl i) = s * e i) (hAnchor : p.p (.inr ()) = s) :
    G.g (diagonalFaithful p) (anchorTangent v) (anchorTangent v) =
      (2 / s) * ∑ i, (star (v i) * v i).re / pairResponse G (e i) (he i) := by
  let f := metricEntryContribution G p (anchorTangent v) (anchorTangent v)
  have hSymm := metricEntryContribution_swap G p (anchorTangent v) (anchorTangent v)
  have hZero (i j : α) : f (.inl i) (.inl j) = 0 := by
    simp [f, metricEntryContribution]
  have hLast : f (.inr ()) (.inr ()) = 0 := by
    simp [f, metricEntryContribution]
  have hEntry (i : α) :
      f (.inl i) (.inr ()) = s⁻¹ * ((star (v i) * v i).re / pairResponse G (e i) (he i)) :=
    entry_of_scaled_masses G p (anchorTangent v) (v i) (by simp)
      s (e i) hs (he i) (hBody i) hAnchor
  rw [metric_diagonal_eq_sum_pairResponse G hNorm]
  change (∑ i, ∑ j, f i j) = _
  rw [sum_anchorEntries f _ hSymm hZero hLast hEntry, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_assoc]

/-- An extra reservoir with arbitrary positive mass leaves the anchored length formula intact
when the tangent vanishes on its row and column. -/
theorem metric_reservedTangent_diagonal (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4)
    (p : Simplex ((α ⊕ Unit) ⊕ Unit)) (v : α → ℂ) (s : ℝ) (hs : 0 < s)
    (e : α → ℝ) (he : ∀ i, 0 < e i)
    (hBody : ∀ i, p.p (.inl (.inl i)) = s * e i) (hAnchor : p.p (.inl (.inr ())) = s) :
    G.g (diagonalFaithful p) (reservedTangent v) (reservedTangent v) =
      (2 / s) * ∑ i, (star (v i) * v i).re / pairResponse G (e i) (he i) := by
  let f := metricEntryContribution G p (reservedTangent v) (reservedTangent v)
  have hSymm := metricEntryContribution_swap G p (reservedTangent v) (reservedTangent v)
  have hDrop : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f (.inl i) (.inl j) := by
    apply sum_reservoirEntries f hSymm
    · intro i
      simp [f, metricEntryContribution, appendScalar]
    · simp [f, metricEntryContribution, appendScalar]
  have hZero (i j : α) : f (.inl (.inl i)) (.inl (.inl j)) = 0 := by
    simp [f, metricEntryContribution, appendScalar]
  have hLast : f (.inl (.inr ())) (.inl (.inr ())) = 0 := by
    simp [f, metricEntryContribution, appendScalar]
  have hEntry (i : α) : f (.inl (.inl i)) (.inl (.inr ())) =
      s⁻¹ * ((star (v i) * v i).re / pairResponse G (e i) (he i)) :=
    entry_of_scaled_masses G p (reservedTangent v) (v i)
      (by simp [appendScalar]) s (e i) hs (he i)
      (hBody i) hAnchor
  rw [metric_diagonal_eq_sum_pairResponse G hNorm]
  change (∑ i, ∑ j, f i j) = _
  rw [hDrop, sum_anchorEntries (fun i j ↦ f (.inl i) (.inl j)) _
    (fun i j ↦ hSymm (.inl i) (.inl j)) hZero hLast hEntry, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_assoc]

end PetzAnchorDiagonal
