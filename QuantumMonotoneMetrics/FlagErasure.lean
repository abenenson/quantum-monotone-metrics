/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import QuantumInfo.Channels.CPTP

/-!
# Faithful two-block flag erasure

Index the input by a two-valued classical flag and a finite quantum coordinate.
The bundled partial trace over the flag sends the two diagonal blocks to their sum.
The qubit example checks the actual state and Hermitian traceless tangent under this channel.
-/

open scoped BigOperators ComplexOrder
open Matrix

noncomputable section

namespace PetzFlagErasure

variable {ι : Type*}

/-- A two-block diagonal matrix with the flag as the first index. -/
def flaggedBlocks (A B : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1 = 0 then A else B) p.2 q.2 else 0

/-- The zero flag selects the first diagonal block. -/
@[simp] theorem flaggedBlocks_zero (A B : Matrix ι ι ℂ) (i j : ι) :
    flaggedBlocks A B (0, i) (0, j) = A i j := by
  simp [flaggedBlocks]

/-- The one flag selects the second diagonal block. -/
@[simp] theorem flaggedBlocks_one (A B : Matrix ι ι ℂ) (i j : ι) :
    flaggedBlocks A B (1, i) (1, j) = B i j := by
  simp [flaggedBlocks]

/-- Erasing a two-valued flag sends its two blocks to their sum. -/
theorem traceLeft_flaggedBlocks [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (CPTPMap.traceLeft (d₁ := Fin 2) (d₂ := ι)).map (flaggedBlocks A B) = A + B := by
  ext i j
  change (∑ a : Fin 2, flaggedBlocks A B (a, i) (a, j)) = (A + B) i j
  simp [Fin.sum_univ_two]

/-- Trace on the flag space equals the sum of the two traces. -/
theorem trace_flaggedBlocks [Fintype ι] (A B : Matrix ι ι ℂ) :
    (flaggedBlocks A B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Block diagonalization preserves the Hermitian property. -/
theorem isHermitian_flaggedBlocks {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (flaggedBlocks A B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [flaggedBlocks, hA.apply, hB.apply]

private theorem flaggedBlocks_mulVec [Fintype ι] (A B : Matrix ι ι ℂ)
    (x : Fin 2 × ι → ℂ) (a : Fin 2) (i : ι) :
    (flaggedBlocks A B *ᵥ x) (a, i) =
      ((if a = 0 then A else B) *ᵥ (fun j ↦ x (a, j))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> simp [flaggedBlocks]

/-- A flag block matrix is positive definite when both blocks are positive definite. -/
theorem posDef_flaggedBlocks [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (flaggedBlocks A B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_flaggedBlocks hA.isHermitian hB.isHermitian) fun x hx ↦ ?_
  let u : ι → ℂ := fun i ↦ x (0, i)
  let v : ι → ℂ := fun i ↦ x (1, i)
  have split : star x ⬝ᵥ (flaggedBlocks A B *ᵥ x) =
      star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ (B *ᵥ v) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flaggedBlocks_mulVec, u, v]
  rw [split]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hx
      funext i
      obtain ⟨a, i⟩ := i
      fin_cases a
      · exact congrFun hu i
      · exact congrFun hv i
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hB.dotProduct_mulVec_pos hv)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu)
      (hB.posSemidef.dotProduct_mulVec_nonneg _)

/-- The first faithful qubit state, with eigenvalues `3/4` and `1/4`. -/
def rho₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)

/-- The second faithful qubit state, with `1/2` on the diagonal and `1/4` elsewhere. -/
def rho₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ((if i = j then 1 / 2 else 1 / 4 : ℝ) : ℂ)

/-- The Pauli `Y` matrix. -/
def Y : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- The equally weighted state on the flag and qubit. -/
def flaggedState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  flaggedBlocks ((1 / 2 : ℂ) • rho₁) ((1 / 2 : ℂ) • rho₂)

/-- The tangent on the flag and qubit, with `13Y/48` in each block. -/
def flaggedTangent : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  flaggedBlocks ((13 / 48 : ℂ) • Y) ((13 / 48 : ℂ) • Y)

/-- The trace-one state on the qubit after flag erasure. -/
def erasedState : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (rho₁ + rho₂)

/-- The tangent on the qubit after flag erasure. -/
def erasedTangent : Matrix (Fin 2) (Fin 2) ℂ := (13 / 24 : ℂ) • Y

/-- The bundled flag erasure sends the flagged state to the average of the qubit states. -/
theorem erase_flaggedState :
    (CPTPMap.traceLeft (d₁ := Fin 2) (d₂ := Fin 2)).map flaggedState = erasedState := by
  rw [flaggedState, traceLeft_flaggedBlocks, erasedState, smul_add]

/-- The bundled flag erasure sends the flagged tangent to `13Y/24`. -/
theorem erase_flaggedTangent :
    (CPTPMap.traceLeft (d₁ := Fin 2) (d₂ := Fin 2)).map flaggedTangent = erasedTangent := by
  rw [flaggedTangent, traceLeft_flaggedBlocks, erasedTangent, ← add_smul]
  congr 1
  norm_num

private theorem posDef_smul_ofReal {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {t : ℝ} (ht : 0 < t) : ((t : ℂ) • A).PosDef := by
  have h : t • A = (t : ℂ) • A := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← h]
  exact hA.smul ht

/-- The diagonal qubit state is positive definite. -/
theorem rho₁_posDef : rho₁.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  by_cases hi : i = 0 <;> norm_num [hi]

/-- The nondiagonal qubit state is a positive multiple of identity plus a Gram matrix. -/
theorem rho₂_posDef : rho₂.PosDef := by
  let x : Fin 2 → ℂ := fun _ ↦ 1
  have h := (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef).add_posSemidef
    (Matrix.posSemidef_vecMulVec_self_star x)
  have he : rho₂ =
      (↑(1 / 4 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + vecMulVec x (star x)) := by
    ext i j
    by_cases hij : i = j <;>
      norm_num [rho₂, x, Matrix.one_apply, Matrix.vecMulVec, hij, ← Complex.ofReal_mul]
  rw [he]
  exact posDef_smul_ofReal h (by norm_num)

/-- The first qubit state has trace one. -/
theorem rho₁_trace : rho₁.trace = 1 := by
  norm_num [rho₁, Matrix.trace, Fin.sum_univ_two, ← Complex.ofReal_add]

/-- The second qubit state has trace one. -/
theorem rho₂_trace : rho₂.trace = 1 := by
  norm_num [rho₂, Matrix.trace, Fin.sum_univ_two, ← Complex.ofReal_add]

private theorem half_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    ((1 / 2 : ℂ) • A).PosDef := by
  have h : (↑(1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by simp
  rw [← h]
  exact posDef_smul_ofReal hA (by norm_num)

/-- The flagged matrix is a faithful trace-one state. -/
theorem flaggedState_faithful : flaggedState.PosDef ∧ flaggedState.trace = 1 := by
  refine ⟨posDef_flaggedBlocks (half_posDef rho₁_posDef) (half_posDef rho₂_posDef), ?_⟩
  norm_num [flaggedState, trace_flaggedBlocks, Matrix.trace_smul, rho₁_trace, rho₂_trace]

/-- Erasing the flag preserves faithfulness and trace one for the witness. -/
theorem erasedState_faithful : erasedState.PosDef ∧ erasedState.trace = 1 := by
  refine ⟨half_posDef (rho₁_posDef.add rho₂_posDef), ?_⟩
  rw [← erase_flaggedState]
  exact ((CPTPMap.traceLeft (d₁ := Fin 2) (d₂ := Fin 2)).TP _).trans flaggedState_faithful.2

/-- Pauli `Y` is Hermitian. -/
theorem Y_isHermitian : Y.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Y]

/-- Pauli `Y` has trace zero. -/
theorem Y_trace : Y.trace = 0 := by
  simp [Y, Matrix.trace]

private theorem Y_real_ratio_isHermitian (a b : ℕ) :
    (((a : ℂ) / (b : ℂ)) • Y).IsHermitian := by
  refine Y_isHermitian.smul ?_
  simp [IsSelfAdjoint]

/-- The flagged tangent is Hermitian and trace zero. -/
theorem flaggedTangent_hermitian_traceless :
    flaggedTangent.IsHermitian ∧ flaggedTangent.trace = 0 := by
  refine ⟨isHermitian_flaggedBlocks (Y_real_ratio_isHermitian 13 48)
    (Y_real_ratio_isHermitian 13 48), ?_⟩
  simp [flaggedTangent, trace_flaggedBlocks, Matrix.trace_smul, Y_trace]

/-- The erased tangent is Hermitian and trace zero. -/
theorem erasedTangent_hermitian_traceless :
    erasedTangent.IsHermitian ∧ erasedTangent.trace = 0 := by
  refine ⟨Y_real_ratio_isHermitian 13 24, ?_⟩
  rw [← erase_flaggedTangent]
  exact ((CPTPMap.traceLeft (d₁ := Fin 2) (d₂ := Fin 2)).TP _).trans
    flaggedTangent_hermitian_traceless.2

/-- The qubit states do not commute with one another. -/
theorem rho₁_not_commute_rho₂ : ¬ Commute rho₁ rho₂ := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) h.eq
  norm_num [rho₁, rho₂, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at hentry

/-- The output state and output tangent do not commute. -/
theorem erased_not_commute : ¬ Commute erasedState erasedTangent := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h.eq
  norm_num [erasedState, erasedTangent, rho₁, rho₂, Y, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.div_re, Complex.normSq] at hentry

/-- The input state and input tangent do not commute. -/
theorem flagged_not_commute : ¬ Commute flaggedState flaggedTangent := by
  intro h
  have hentry := congrArg
    (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ (M (0, 0) (0, 1)).im) h.eq
  norm_num [flaggedState, flaggedTangent, flaggedBlocks, rho₁, Y, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_im, Complex.mul_re, Complex.div_im,
    Complex.div_re, Complex.normSq] at hentry

end PetzFlagErasure
