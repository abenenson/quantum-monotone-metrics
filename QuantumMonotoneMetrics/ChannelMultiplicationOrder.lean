/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.StateMetric
import QuantumInfo.Channels.Dual
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Channel bounds for the left and right density multiplication operators -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace PetzChannelMultiplicationOrder

open QuantumMonotoneMetrics

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Row-index-first vectorization of a matrix, compatible with the channel transfer matrix. -/
abbrev vectorize (X : Mat α) : α × α → ℂ := Xᵀ.vec

/-- The transfer matrix of left multiplication by the density. -/
def leftMultiplication (ρ : Mat α) : Mat (α × α) := ρ ⊗ₖ (1 : Mat α)

/-- The transfer matrix of right multiplication by the density. -/
def rightMultiplication (ρ : Mat α) : Mat (α × α) := (1 : Mat α) ⊗ₖ ρᵀ

/-- The left transfer matrix acts by left multiplication on vectorized matrices. -/
theorem leftMultiplication_vec (ρ X : Mat α) :
    leftMultiplication ρ *ᵥ vectorize X = vectorize (ρ * X) := by
  rw [leftMultiplication, kronecker_mulVec_vec, Matrix.one_mul]
  change (Xᵀ * ρᵀ).vec = (ρ * X)ᵀ.vec
  rw [transpose_mul]

/-- The right transfer matrix acts by right multiplication on vectorized matrices. -/
theorem rightMultiplication_vec (ρ X : Mat α) :
    rightMultiplication ρ *ᵥ vectorize X = vectorize (X * ρ) := by
  rw [rightMultiplication, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]
  change (ρᵀ * Xᵀ).vec = (X * ρ)ᵀ.vec
  rw [transpose_mul]

/-- Left multiplication by a positive-definite matrix is positive definite. -/
theorem leftMultiplication_posDef {ρ : Mat α} (hρ : ρ.PosDef) :
    (leftMultiplication ρ).PosDef :=
  hρ.kronecker PosDef.one

/-- Right multiplication by a positive-definite matrix is positive definite. -/
theorem rightMultiplication_posDef {ρ : Mat α} (hρ : ρ.PosDef) :
    (rightMultiplication ρ).PosDef :=
  PosDef.one.kronecker hρ.transpose

omit [DecidableEq α] in
private theorem stdBasis_repr_eq_vec (X : Mat α) :
    ⇑((Matrix.stdBasis ℂ α α).repr X) = vectorize X := by
  funext p
  cases p
  simp [Matrix.stdBasis, Module.Basis.repr_reindex, Matrix.ofLinearEquiv]

omit [DecidableEq β] in
/-- Applying the channel transfer matrix agrees with applying the channel before vectorization. -/
theorem toMatrix_vec (M : MatrixMap α β ℂ) (X : Mat α) :
    M.toMatrix *ᵥ vectorize X = vectorize (M X) := by
  simpa only [MatrixMap.toMatrix, stdBasis_repr_eq_vec] using
    LinearMap.toMatrix_mulVec_repr (stdBasis ℂ α α) (stdBasis ℂ β β) M X

omit [DecidableEq α] in
private theorem vec_dot_eq_trace (X Y : Mat α) :
    star (vectorize X) ⬝ᵥ vectorize Y = (Xᴴ * Y).trace := by
  rw [star_vec_dotProduct_vec, ← trace_transpose, transpose_mul, transpose_transpose,
    conjTranspose_transpose, trace_mul_comm]
  rfl

omit [DecidableEq β] in
private theorem map_conjTranspose {M : MatrixMap α β ℂ} (hM : M.IsCompletelyPositive)
    (X : Mat α) : M Xᴴ = (M X)ᴴ := by
  obtain ⟨K, rfl⟩ := MatrixMap.IsCompletelyPositive.exists_kraus M hM
  simp [MatrixMap.of_kraus, conjTranspose_mul, conjTranspose_sum, Matrix.mul_assoc]

omit [Fintype α] [DecidableEq α] in
private theorem vectorize_surjective : Function.Surjective (vectorize (α := α)) := by
  intro x
  exact ⟨Matrix.of (fun i j ↦ x (i, j)), rfl⟩

private theorem dot_congr_left {x y : α × α → ℂ}
    (h : ∀ z : α × α → ℂ, star z ⬝ᵥ x = star z ⬝ᵥ y) : x = y := by
  funext p
  simpa [dotProduct, Pi.single_apply] using h (Pi.single p 1)

omit [DecidableEq α] [DecidableEq β] in
private theorem dot_adjoint (M : Matrix β α ℂ) (x : α → ℂ) (y : β → ℂ) :
    star x ⬝ᵥ (Mᴴ *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec]

omit [DecidableEq α] [DecidableEq β] in
private theorem dot_transfer (V : Matrix β α ℂ) (x : β → ℂ) (y : α → ℂ) :
    star x ⬝ᵥ (V *ᵥ y) = star (Vᴴ *ᵥ x) ⬝ᵥ y := by
  simpa only [conjTranspose_conjTranspose] using (dot_adjoint Vᴴ x y)

/-- The matrix of the trace dual is the Hilbert–Schmidt adjoint of a CP map. -/
theorem conjTranspose_toMatrix_vec {M : MatrixMap α β ℂ} (hM : M.IsCompletelyPositive)
    (X : Mat β) : M.toMatrixᴴ *ᵥ vectorize X = vectorize (M.dual X) := by
  apply dot_congr_left
  intro z
  obtain ⟨Y, rfl⟩ := vectorize_surjective z
  rw [dot_adjoint, toMatrix_vec, vec_dot_eq_trace, vec_dot_eq_trace, ← map_conjTranspose hM,
    MatrixMap.Dual.trace_eq]

private theorem trace_le_trace_of_le_mul (ρ : Mat α) (hρ : ρ.PosSemidef)
    {X Y : Mat α} (hXY : X ≤ Y) : (ρ * X).trace ≤ (ρ * Y).trace := by
  have h := Matrix.PosSemidef.trace_mul_nonneg hρ (Matrix.le_iff.mp hXY)
  rwa [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at h

/-- Applying any channel to the right multiplication operator is dominated by right
multiplication at the output density. -/
theorem channel_rightMultiplication_le (Φ : CPTPMap α β ℂ) (ρ : Mat α)
    (hρ : ρ.PosDef) (hσ : (Φ.map ρ).PosDef) :
    Φ.map.toMatrix * rightMultiplication ρ * Φ.map.toMatrixᴴ ≤
      rightMultiplication (Φ.map ρ) := by
  let V := Φ.map.toMatrix
  let D := Φ.map.dual
  have hDcp : D.IsCompletelyPositive := Φ.cp.dual
  have hD1 : D 1 ≤ 1 := le_of_eq (MatrixMap.dual_Unital Φ.TP : D 1 = 1)
  rw [Matrix.le_iff]
  change (rightMultiplication (Φ.map ρ) - V * rightMultiplication ρ * Vᴴ).PosSemidef
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((rightMultiplication_posDef hσ).isHermitian.sub
      (isHermitian_mul_mul_conjTranspose V (rightMultiplication_posDef hρ).isHermitian)) ?_
  intro x
  obtain ⟨X, rfl⟩ := vectorize_surjective x
  simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
  have hAdj : Vᴴ *ᵥ vectorize X = vectorize (D X) := conjTranspose_toMatrix_vec Φ.cp X
  rw [dot_transfer V, hAdj,
    rightMultiplication_vec, rightMultiplication_vec, vec_dot_eq_trace, vec_dot_eq_trace]
  rw [sub_nonneg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ ρ,
    trace_mul_comm _ (Φ.map ρ), MatrixMap.Dual.trace_eq]
  exact trace_le_trace_of_le_mul ρ hρ.posSemidef
    (MatrixMap.cp_subunital_kadison_schwarz hDcp hD1 X)

/-- Applying any channel to the left multiplication operator is dominated by left
multiplication at the output density. -/
theorem channel_leftMultiplication_le (Φ : CPTPMap α β ℂ) (ρ : Mat α)
    (hρ : ρ.PosDef) (hσ : (Φ.map ρ).PosDef) :
    Φ.map.toMatrix * leftMultiplication ρ * Φ.map.toMatrixᴴ ≤
      leftMultiplication (Φ.map ρ) := by
  let V := Φ.map.toMatrix
  let D := Φ.map.dual
  have hDcp : D.IsCompletelyPositive := Φ.cp.dual
  have hD1 : D 1 ≤ 1 := le_of_eq (MatrixMap.dual_Unital Φ.TP : D 1 = 1)
  rw [Matrix.le_iff]
  change (leftMultiplication (Φ.map ρ) - V * leftMultiplication ρ * Vᴴ).PosSemidef
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((leftMultiplication_posDef hσ).isHermitian.sub
      (isHermitian_mul_mul_conjTranspose V (leftMultiplication_posDef hρ).isHermitian)) ?_
  intro x
  obtain ⟨X, rfl⟩ := vectorize_surjective x
  simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
  have hAdj : Vᴴ *ᵥ vectorize X = vectorize (D X) := conjTranspose_toMatrix_vec Φ.cp X
  rw [dot_transfer V, hAdj,
    leftMultiplication_vec, leftMultiplication_vec, vec_dot_eq_trace, vec_dot_eq_trace]
  have hcycle {γ : Type} [Fintype γ] (R Z : Mat γ) :
      (Zᴴ * (R * Z)).trace = (R * (Z * Zᴴ)).trace := by
    rw [trace_mul_comm Zᴴ, Matrix.mul_assoc]
  rw [sub_nonneg, hcycle ρ, hcycle (Φ.map ρ), MatrixMap.Dual.trace_eq]
  have hSchwarz := MatrixMap.cp_subunital_kadison_schwarz hDcp hD1 Xᴴ
  exact trace_le_trace_of_le_mul ρ hρ.posSemidef
    (by simpa only [map_conjTranspose hDcp X, conjTranspose_conjTranspose] using hSchwarz)

end PetzChannelMultiplicationOrder
