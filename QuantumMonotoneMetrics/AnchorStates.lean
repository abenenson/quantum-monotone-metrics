/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.AnchorBasis
import QuantumMonotoneMetrics.UnitaryCovariance

/-! # Diagonal densities for an anchor and a scalar reservoir -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace PetzReservoir

open CencovPetz QuantumMonotoneMetrics PetzUnitaryCovariance

variable {β : Type} [Fintype β]

/-- The common real factor normalizing the anchored output and the reservoir input. -/
def normalScale (B : Matrix β β ℂ) : ℝ := (B.trace.re + 1)⁻¹

private theorem trace_re_add_one_pos {B : Matrix β β ℂ} (hB : B.PosDef) :
    0 < B.trace.re + 1 := by
  have h : 0 ≤ B.trace.re := (Complex.le_def.mp hB.posSemidef.trace_nonneg).1
  positivity

/-- The common normalization factor is positive. -/
theorem normalScale_pos {B : Matrix β β ℂ} (hB : B.PosDef) : 0 < normalScale B :=
  inv_pos.mpr (trace_re_add_one_pos hB)

/-- The real and complex expressions for the common normalization agree. -/
theorem normalScale_coe {B : Matrix β β ℂ} (hB : B.PosDef) :
    (normalScale B : ℂ) = (B.trace + 1)⁻¹ := by
  have h : (B.trace.re : ℂ) = B.trace :=
    (Complex.eq_re_of_ofReal_le hB.posSemidef.trace_nonneg).symm
  simp only [normalScale, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, h]

variable [DecidableEq β]

private theorem sum_eigenvalues_re {X : Matrix β β ℂ} (hX : X.IsHermitian) :
    (∑ i, hX.eigenvalues i) = X.trace.re := by
  have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
  change X.trace.re = Complex.reLm (∑ i, (hX.eigenvalues i : ℂ)) at h
  rw [map_sum] at h
  have hre (t : ℝ) : Complex.reLm (t : ℂ) = t := Complex.ofReal_re t
  simpa only [hre] using h.symm

/-- The eigenvalues of the anchored state form an interior simplex. -/
def anchorSimplex {B : Matrix β β ℂ} (hB : B.PosDef) : Simplex (β ⊕ Unit) where
  p := Sum.elim (fun i ↦ normalScale B * hB.isHermitian.eigenvalues i) (fun _ ↦ normalScale B)
  pos := by
    intro j
    cases j with
    | inl i => exact mul_pos (normalScale_pos hB) (hB.eigenvalues_pos i)
    | inr i => exact normalScale_pos hB
  sum_eq_one := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      ← Finset.mul_sum, sum_eigenvalues_re]
    calc
      _ = normalScale B * (B.trace.re + 1) := by ring
      _ = 1 := inv_mul_cancel₀ (trace_re_add_one_pos hB).ne'

/-- The first block contains the scaled system eigenvalues. -/
@[simp] theorem anchorSimplex_system {B : Matrix β β ℂ} (hB : B.PosDef) (i : β) :
    (anchorSimplex hB).p (.inl i) = normalScale B * hB.isHermitian.eigenvalues i := rfl

/-- The anchor has weight equal to the common scale. -/
@[simp] theorem anchorSimplex_anchor {B : Matrix β β ℂ} (hB : B.PosDef) (i : Unit) :
    (anchorSimplex hB).p (.inr i) = normalScale B := rfl

omit [DecidableEq β] in
private theorem gap_trace_pos {A B : Matrix β β ℂ} (h : A ≤ B) (hne : A ≠ B) :
    0 < (B - A).trace :=
  trace_pos (Matrix.le_iff.mp h) (fun hz ↦ hne (sub_eq_zero.mp hz).symm)

/-- The eigenvalues of the anchored input and its positive reservoir form a simplex. -/
def reservedSimplex {A B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B)
    (hne : A ≠ B) : Simplex ((β ⊕ Unit) ⊕ Unit) where
  p := Sum.elim
    (Sum.elim (fun i ↦ normalScale B * hA.isHermitian.eigenvalues i) (fun _ ↦ normalScale B))
    (fun _ ↦ normalScale B * (B - A).trace.re)
  pos := by
    intro j
    rcases j with (i | i) | i
    · exact mul_pos (normalScale_pos hB) (hA.eigenvalues_pos i)
    · exact normalScale_pos hB
    · exact mul_pos (normalScale_pos hB) (Complex.lt_def.mp (gap_trace_pos h hne)).1
  sum_eq_one := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      ← Finset.mul_sum, sum_eigenvalues_re, Matrix.trace_sub, Complex.sub_re]
    calc
      _ = normalScale B * (B.trace.re + 1) := by ring
      _ = 1 := inv_mul_cancel₀ (trace_re_add_one_pos hB).ne'

/-- The retained system has the input eigenvalues with the common scale. -/
@[simp] theorem reservedSimplex_system {A B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A ≤ B) (hne : A ≠ B) (i : β) :
    (reservedSimplex hA hB h hne).p (.inl (.inl i)) =
      normalScale B * hA.isHermitian.eigenvalues i := rfl

/-- The retained anchor has the same weight as in the output. -/
@[simp] theorem reservedSimplex_anchor {A B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A ≤ B) (hne : A ≠ B) (i : Unit) :
    (reservedSimplex hA hB h hne).p (.inl (.inr i)) = normalScale B := rfl

/-- The reservoir weight is the scaled trace of the operator gap. -/
@[simp] theorem reservedSimplex_reservoir {A B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A ≤ B) (hne : A ≠ B) (i : Unit) :
    (reservedSimplex hA hB h hne).p (.inr i) = normalScale B * (B - A).trace.re := rfl

private def eigenDiagonal {X : Matrix β β ℂ} (hX : X.IsHermitian) : Matrix β β ℂ :=
  diagonal (fun i ↦ (hX.eigenvalues i : ℂ))

private theorem eigenDiagonal_conjugate {X : Matrix β β ℂ} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix β β ℂ) * eigenDiagonal hX *
      star (hX.eigenvectorUnitary : Matrix β β ℂ) = X := hX.spectral_theorem.symm

private theorem diagonalFaithful_val_eq {ι : Type} [Fintype ι] [DecidableEq ι] (p : Simplex ι) :
    (diagonalFaithful p).val = diagonal (fun i ↦ (p.p i : ℂ)) := by
  change diagonalMatrix p.p = _
  unfold diagonalMatrix
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Conjugating the output diagonal state reconstructs the normalized anchored matrix. -/
theorem anchorSimplex_conjugateState_val {B : Matrix β β ℂ} (hB : B.PosDef) :
    (conjugateState (extendUnitary hB.isHermitian.eigenvectorUnitary)
      (diagonalFaithful (anchorSimplex hB))).val = (normalScale B : ℂ) • appendScalar B 1 := by
  have hdiag : (diagonalFaithful (anchorSimplex hB)).val =
      (normalScale B : ℂ) • appendScalar (eigenDiagonal hB.isHermitian) 1 := by
    rw [diagonalFaithful_val_eq, eigenDiagonal, appendScalar_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    cases i <;> simp [anchorSimplex, smul_eq_mul, Complex.ofReal_mul]
  change (CPTPMap.ofUnitary _).map (diagonalFaithful (anchorSimplex hB)).val = _
  rw [hdiag, map_smul, unitary_apply, conjugate_Uext_appendScalar, eigenDiagonal_conjugate]

/-- Conjugating the input diagonal state reconstructs the normalized reservoir state. -/
theorem reservedSimplex_conjugateState_val {A B : Matrix β β ℂ} (hA : A.PosDef)
    (hB : B.PosDef) (h : A ≤ B) (hne : A ≠ B) :
    (conjugateState (extendUnitary (extendUnitary hA.isHermitian.eigenvectorUnitary))
      (diagonalFaithful (reservedSimplex hA hB h hne))).val =
      (normalScale B : ℂ) • appendScalar (appendScalar A 1) (B - A).trace := by
  have hgap : ((B - A).trace.re : ℂ) = (B - A).trace :=
    (Complex.eq_re_of_ofReal_le (gap_trace_pos h hne).le).symm
  have hdiag : (diagonalFaithful (reservedSimplex hA hB h hne)).val =
      (normalScale B : ℂ) •
        appendScalar (appendScalar (eigenDiagonal hA.isHermitian) 1) (B - A).trace := by
    rw [diagonalFaithful_val_eq, eigenDiagonal, appendScalar_diagonal, appendScalar_diagonal,
      ← Matrix.diagonal_smul]
    congr 1
    funext i
    rcases i with (i | i) | i
    · simp [reservedSimplex, smul_eq_mul, Complex.ofReal_mul]
    · simp [reservedSimplex, smul_eq_mul]
    · change (↑(normalScale B * (B - A).trace.re) : ℂ) = (normalScale B : ℂ) * (B - A).trace
      rw [Complex.ofReal_mul, hgap]
  change (CPTPMap.ofUnitary _).map (diagonalFaithful (reservedSimplex hA hB h hne)).val = _
  rw [hdiag, map_smul, unitary_apply, conjugate_Uext_appendScalar, conjugate_Uext_appendScalar,
    eigenDiagonal_conjugate]

end PetzReservoir
