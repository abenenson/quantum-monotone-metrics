/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.UnitaryCovariance

/-!
# Diagonal and off-diagonal decomposition of traceless Hermitian tangents

On a finite ordered alphabet, a traceless Hermitian tangent is the sum of its
traceless real diagonal and one Hermitian tangent for each strictly ordered pair.
-/

noncomputable section

namespace PetzTangentDecomposition

open QuantumMonotoneMetrics PetzUnitaryCovariance

variable {α : Type} [Fintype α]

/-- The real diagonal of a Hermitian tangent is zero-sum. -/
def tangentDiagonal (A : Tangent α) : CencovPetz.tangentSpace α :=
  ⟨fun i ↦ (A.val.val i i).re, by
    apply (CencovPetz.tangentSpace.mem_iff (α := α)).mpr
    have h := congrArg Complex.re (tangent_trace_eq_zero A)
    simpa [Matrix.trace, Complex.re_sum] using h⟩

private theorem diagonal_is_real (A : Tangent α) (i : α) :
    ((A.val.val i i).re : ℂ) = A.val.val i i := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · have h := Complex.im_eq_zero_iff_isSelfAdjoint (A.val.val i i)
    have hHermitian : A.val.val.IsHermitian := A.val.property
    exact (Complex.ofReal_im _).trans (h.mpr (hHermitian.apply i i)).symm

variable [LinearOrder α]

private abbrev OrderedPair (α : Type) [LT α] :=
  {p : α × α // p.1 < p.2}

private def tangentEntry (i j : α) : Tangent α →+ ℂ where
  toFun A := A.val.val i j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem ordered_pair_entry (A : Tangent α) (p : OrderedPair α) (i j : α) :
    tangentEntry i j (pairTangent (ne_of_lt p.property) (A.val.val p.val.1 p.val.2)) =
      (if p.val = (i, j) then A.val.val i j else 0) +
      (if p.val = (j, i) then A.val.val i j else 0) := by
  change (pairTangent (ne_of_lt p.property) (A.val.val p.val.1 p.val.2)).val.val i j = _
  rw [pairTangent_val, Matrix.add_apply]
  simp only [Matrix.single_apply, Prod.ext_iff]
  apply congrArg₂ (· + ·)
  · by_cases h : p.val.1 = i ∧ p.val.2 = j
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
  · by_cases h : p.val.1 = j ∧ p.val.2 = i
    · have hHermitian : A.val.val.IsHermitian := A.val.property
      simp [h.1, h.2, hHermitian.apply i j]
    · have h' : ¬ (p.val.2 = i ∧ p.val.1 = j) := fun hh => h ⟨hh.2, hh.1⟩
      simp only [h, h', ↓reduceIte]

private theorem sum_ordered_pair_ite (i j : α) (z : ℂ) :
    (∑ p : OrderedPair α, if p.val = (i, j) then z else 0) =
      if i < j then z else 0 := by
  by_cases hij : i < j
  · rw [ite_eq_left hij]
    let q : OrderedPair α := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single q]
    · exact ite_eq_left rfl
    · intro p _ hp
      exact ite_eq_right fun heq => hp (Subtype.ext heq)
    · intro hq
      exact (hq (Finset.mem_univ q)).elim
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    apply hij
    have h := p.property
    rw [hp] at h
    exact h

/-- Sum the diagonal tangent and one off-diagonal tangent for each unordered pair. -/
theorem tangent_eq_diagonal_add_pairs (A : Tangent α) :
    A = diagonalTangent (tangentDiagonal A) +
      ∑ p : {p : α × α // p.1 < p.2},
        pairTangent (ne_of_lt p.property) (A.val.val p.val.1 p.val.2) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change tangentEntry i j A = tangentEntry i j (_ + _)
  rw [map_add, map_sum]
  simp only [ordered_pair_entry, Finset.sum_add_distrib, sum_ordered_pair_ite]
  change A.val.val i j =
    diagonalMatrix (tangentDiagonal A : α → ℝ) i j + (_ + _)
  simp only [diagonalMatrix, Matrix.diagonal_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
  · simp [tangentDiagonal, diagonal_is_real]
  · simp [hji, ne_of_gt hji, not_lt_of_gt hji]

end PetzTangentDecomposition
