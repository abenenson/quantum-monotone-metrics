/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.ReservoirChannel
import QuantumMonotoneMetrics.StateMetric

/-! # Basis transport with a one-dimensional anchor -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace PetzReservoir

open QuantumMonotoneMetrics

variable {β : Type}

private def anchorColumn (v : β → ℂ) : Matrix β Unit ℂ :=
  Matrix.of fun i _ ↦ v i

/-- The Hermitian tangent joining the system vector to the scalar anchor. -/
def anchorMatrix (v : β → ℂ) : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ :=
  Matrix.fromBlocks 0 (anchorColumn v) (anchorColumn v)ᴴ 0

/-- The system block of the anchored tangent is zero. -/
@[simp] theorem anchorMatrix_inl_inl (v : β → ℂ) (i j : β) :
    anchorMatrix v (.inl i) (.inl j) = 0 := rfl

/-- The column from the system to the anchor is the input vector. -/
@[simp] theorem anchorMatrix_inl_inr (v : β → ℂ) (i : β) (j : Unit) :
    anchorMatrix v (.inl i) (.inr j) = v i := rfl

/-- The row from the anchor to the system is the conjugate of the input vector. -/
@[simp] theorem anchorMatrix_inr_inl (v : β → ℂ) (i : Unit) (j : β) :
    anchorMatrix v (.inr i) (.inl j) = star (v j) := rfl

/-- The anchor diagonal entry of the tangent is zero. -/
@[simp] theorem anchorMatrix_inr_inr (v : β → ℂ) (i j : Unit) :
    anchorMatrix v (.inr i) (.inr j) = 0 := rfl

/-- The anchor matrix is Hermitian. -/
theorem anchorMatrix_isHermitian (v : β → ℂ) : (anchorMatrix v).IsHermitian :=
  Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero

variable [Fintype β]

/-- Only the off-diagonal anchor blocks contribute entries, so the trace is zero. -/
theorem anchorMatrix_trace (v : β → ℂ) : (anchorMatrix v).trace = 0 := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- The anchored tangent in the real tangent space of faithful densities. -/
def anchorTangent (v : β → ℂ) : Tangent (β ⊕ Unit) := by
  refine ⟨⟨anchorMatrix v, anchorMatrix_isHermitian v⟩, ?_⟩
  change (anchorMatrix v).trace.re = 0
  rw [anchorMatrix_trace, Complex.zero_re]

/-- The matrix underlying the anchored tangent. -/
@[simp] theorem anchorTangent_val (v : β → ℂ) : (anchorTangent v).val.val = anchorMatrix v := rfl

/-- The same anchored tangent when the additional reservoir has zero tangent. -/
def reservedTangent (v : β → ℂ) : Tangent ((β ⊕ Unit) ⊕ Unit) := by
  have hHerm : (appendScalar (anchorMatrix v) 0).IsHermitian :=
    appendScalar_isHermitian (anchorMatrix_isHermitian v) 0
  refine ⟨⟨appendScalar (anchorMatrix v) 0, hHerm⟩, ?_⟩
  change (appendScalar (anchorMatrix v) 0).trace.re = 0
  rw [trace_appendScalar, anchorMatrix_trace, add_zero, Complex.zero_re]

/-- The matrix underlying the tangent with a reservoir. -/
@[simp] theorem reservedTangent_val (v : β → ℂ) :
    (reservedTangent v).val.val = appendScalar (anchorMatrix v) 0 := rfl

/-- Appending scalars respects multiplication of matching blocks. -/
theorem appendScalar_mul (A B : Matrix β β ℂ) (s t : ℂ) :
    appendScalar A s * appendScalar B t = appendScalar (A * B) (s * t) := by
  have h (a b : ℂ) : (Matrix.of (fun _ _ : Unit ↦ a)) * (Matrix.of (fun _ _ ↦ b)) =
      Matrix.of (fun _ _ ↦ a * b) := by
    ext i j
    simp [Matrix.mul_apply]
  simp only [appendScalar, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, h]

omit [Fintype β] in
/-- Conjugate transpose applies to both blocks. -/
theorem appendScalar_conjTranspose (A : Matrix β β ℂ) (t : ℂ) :
    (appendScalar A t)ᴴ = appendScalar Aᴴ (star t) := by
  ext i j
  cases i <;> cases j <;> simp [appendScalar, Matrix.conjTranspose_apply]

omit [Fintype β] in
/-- Scalar multiplication acts on both blocks of the appended matrix. -/
theorem smul_appendScalar {R : Type} [SMulZeroClass R ℂ] (c : R) (A : Matrix β β ℂ) (t : ℂ) :
    c • appendScalar A t = appendScalar (c • A) (c • t) := by
  ext i j
  cases i <;> cases j <;> simp [appendScalar]

/-- Conjugation acts on the system and leaves the appended scalar unchanged. -/
theorem conjugate_appendScalar (U A : Matrix β β ℂ) (t : ℂ) :
    appendScalar U 1 * appendScalar A t * (appendScalar U 1)ᴴ =
      appendScalar (U * A * Uᴴ) t := by
  rw [appendScalar_conjTranspose, star_one, appendScalar_mul, appendScalar_mul, one_mul, mul_one]

private theorem mul_anchorColumn (U : Matrix β β ℂ) (v : β → ℂ) :
    U * anchorColumn v = anchorColumn (U *ᵥ v) := by
  ext i j
  rfl

variable [DecidableEq β]

omit [Fintype β] in
/-- A diagonal system with an appended scalar is diagonal on the sum of indices. -/
theorem appendScalar_diagonal (d : β → ℂ) (t : ℂ) :
    appendScalar (diagonal d) t = diagonal (Sum.elim d (fun _ : Unit ↦ t)) := by
  have h : (Matrix.of (fun _ _ : Unit ↦ t)) = diagonal (fun _ ↦ t) := by
    ext i j
    cases i
    cases j
    simp
  rw [appendScalar, h, Matrix.fromBlocks_diagonal]

private theorem scalarBlock_one : (Matrix.of (fun _ _ : Unit ↦ (1 : ℂ))) = 1 := by
  ext i j
  cases i
  cases j
  simp

/-- Extend a change of eigenbasis by the identity on the anchor. -/
def extendUnitary (U : Matrix.unitaryGroup β ℂ) : Matrix.unitaryGroup (β ⊕ Unit) ℂ := by
  refine ⟨appendScalar (U : Matrix β β ℂ) 1, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have hU : (U : Matrix β β ℂ) * star (U : Matrix β β ℂ) = 1 := Unitary.coe_mul_star_self U
  rw [star_eq_conjTranspose, appendScalar_conjTranspose, star_one, appendScalar_mul, mul_one,
    ← star_eq_conjTranspose, hU]
  simp only [appendScalar, scalarBlock_one, Matrix.fromBlocks_one]

/-- The extended unitary is the original system matrix with a scalar identity appended. -/
@[simp] theorem extendUnitary_coe (U : Matrix.unitaryGroup β ℂ) :
    ↑(extendUnitary U) = appendScalar (U : Matrix β β ℂ) 1 := rfl

/-- Conjugate a block-diagonal state by the extended unitary. -/
theorem conjugate_Uext_appendScalar (U : Matrix.unitaryGroup β ℂ) (A : Matrix β β ℂ) (t : ℂ) :
    (extendUnitary U : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) * appendScalar A t *
        star (extendUnitary U : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) =
      appendScalar ((U : Matrix β β ℂ) * A * star (U : Matrix β β ℂ)) t := by
  simpa only [extendUnitary_coe, star_eq_conjTranspose] using
    conjugate_appendScalar (U : Matrix β β ℂ) A t

omit [DecidableEq β] in
/-- Conjugation changes the anchor column by the system change of basis. -/
theorem conjugate_appendScalar_anchorMatrix (U : Matrix β β ℂ) (v : β → ℂ) :
    appendScalar U 1 * anchorMatrix v * (appendScalar U 1)ᴴ = anchorMatrix (U *ᵥ v) := by
  rw [appendScalar_conjTranspose, star_one]
  simp only [appendScalar, scalarBlock_one, anchorMatrix, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
  rw [← Matrix.conjTranspose_mul, mul_anchorColumn]

/-- Conjugate the anchor tangent by the extended unitary. -/
theorem conjugate_Uext_anchorMatrix (U : Matrix.unitaryGroup β ℂ) (v : β → ℂ) :
    (extendUnitary U : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) * anchorMatrix v *
        star (extendUnitary U : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) =
      anchorMatrix ((U : Matrix β β ℂ) *ᵥ v) := by
  simpa only [extendUnitary_coe, star_eq_conjTranspose] using
    conjugate_appendScalar_anchorMatrix (U : Matrix β β ℂ) v

end PetzReservoir
