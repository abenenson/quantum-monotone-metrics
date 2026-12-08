/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import CencovPetz.MarkovMorphism
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.PosDef
import QuantumInfo.Channels.Bundled

/-!
# Rectangular Markov morphisms as quantum channels

A classical kernel `κ : MarkovMorphism α β` defines the channel with Kraus matrices
`√(κ.K a b) |b⟩⟨a|`. The output is diagonal, with the classical pushforward of
input diagonal entries. The positive-column condition preserves faithful inputs.

## Main results

* `CencovPetz.MarkovMorphism.toCPTPMap` gives the bundled channel on arbitrary finite types.
* `CencovPetz.MarkovMorphism.toCPTPMap_apply` computes its action on a matrix.
* `CencovPetz.MarkovMorphism.toCPTPMap_posDef` proves preservation of positive definiteness.
-/

open scoped BigOperators ComplexOrder

noncomputable section

namespace CencovPetz.MarkovMorphism

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The Kraus matrix associated with an input and output coordinate. -/
private def krausMatrix (κ : MarkovMorphism α β) (ab : α × β) : Matrix β α ℂ :=
  Matrix.single ab.2 ab.1 (Real.sqrt (κ.K ab.1 ab.2) : ℂ)

omit [DecidableEq α] [DecidableEq β] in
private theorem krausCoeff_sq (κ : MarkovMorphism α β) (a : α) (b : β) :
    (Real.sqrt (κ.K a b) : ℂ) * (Real.sqrt (κ.K a b) : ℂ) = (κ.K a b : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (κ.nonneg a b)]

private theorem kraus_adjoint_mul (κ : MarkovMorphism α β) (a : α) (b : β) :
    (κ.krausMatrix (a, b)).conjTranspose * κ.krausMatrix (a, b) =
      Matrix.single a a (κ.K a b : ℂ) := by
  simp only [krausMatrix, Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
    Matrix.single_mul_single_same, krausCoeff_sq]

private theorem kraus_mul_mul_adjoint (κ : MarkovMorphism α β) (X : Matrix α α ℂ)
    (a : α) (b : β) :
    κ.krausMatrix (a, b) * X * (κ.krausMatrix (a, b)).conjTranspose =
      Matrix.single b b (X a a * (κ.K a b : ℂ)) := by
  simp only [krausMatrix, Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
    Matrix.single_mul_mul_single]
  rw [mul_comm (Real.sqrt (κ.K a b) : ℂ) (X a a), mul_assoc, krausCoeff_sq]

private theorem kraus_normalization (κ : MarkovMorphism α β) :
    (∑ ab : α × β, (κ.krausMatrix ab).conjTranspose * κ.krausMatrix ab) = 1 := by
  simp only [Fintype.sum_prod_type, kraus_adjoint_mul]
  calc
    (∑ a : α, ∑ b : β, Matrix.single a a (κ.K a b : ℂ)) =
        ∑ a : α, Matrix.single a a (∑ b : β, (κ.K a b : ℂ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (map_sum (Matrix.singleAddMonoidHom (α := ℂ) a a)
        (fun b : β ↦ (κ.K a b : ℂ)) Finset.univ).symm
    _ = 1 := by
      simp only [← Complex.ofReal_sum, κ.row_sum_eq_one, Complex.ofReal_one,
        Matrix.sum_single_one]

/-- The bundled CPTP channel which applies the kernel to the input diagonal. -/
def toCPTPMap (κ : MarkovMorphism α β) : CPTPMap α β ℂ :=
  CPTPMap.of_kraus_CPTPMap κ.krausMatrix κ.kraus_normalization

/-- The lifted channel discards off-diagonal entries and acts on diagonal entries by `κ`. -/
theorem toCPTPMap_apply (κ : MarkovMorphism α β) (X : Matrix α α ℂ) :
    κ.toCPTPMap.map X = Matrix.diagonal (fun b ↦ ∑ a, X a a * (κ.K a b : ℂ)) := by
  change MatrixMap.of_kraus κ.krausMatrix κ.krausMatrix X = _
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, kraus_mul_mul_adjoint]
  rw [Finset.sum_comm]
  calc
    (∑ b : β, ∑ a : α, Matrix.single b b (X a a * (κ.K a b : ℂ))) =
        ∑ b : β, Matrix.single b b (∑ a : α, X a a * (κ.K a b : ℂ)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (map_sum (Matrix.singleAddMonoidHom (α := ℂ) b b)
        (fun a : α ↦ X a a * (κ.K a b : ℂ)) Finset.univ).symm
    _ = _ := Matrix.sum_single_eq_diagonal _

/-- On a diagonal input the output entries are exactly the kernel pushforward. -/
theorem toCPTPMap_apply_diagonal (κ : MarkovMorphism α β) (x : α → ℂ) :
    κ.toCPTPMap.map (Matrix.diagonal x) =
      Matrix.diagonal (fun b ↦ ∑ a, x a * (κ.K a b : ℂ)) := by
  simp only [toCPTPMap_apply, Matrix.diagonal_apply_eq]

/-- A positive-definite input has positive-definite output under the lifted kernel. -/
theorem toCPTPMap_posDef (κ : MarkovMorphism α β) {X : Matrix α α ℂ} (hX : X.PosDef) :
    (κ.toCPTPMap.map X).PosDef := by
  rw [toCPTPMap_apply]
  refine Matrix.PosDef.diagonal fun b ↦ ?_
  have hpos (a : α) : 0 < (X a a).re := (Complex.lt_def.mp (hX.diag_pos (i := a))).1
  have hreal (a : α) : X a a = ((X a a).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (by exact (hX.diag_pos (i := a)).le)
  have hsum : (∑ a : α, X a a * (κ.K a b : ℂ)) =
      (↑(∑ a : α, (X a a).re * κ.K a b) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      X a a * (κ.K a b : ℂ) = ((X a a).re : ℂ) * (κ.K a b : ℂ) :=
        congrArg (fun z : ℂ ↦ z * (κ.K a b : ℂ)) (hreal a)
      _ = (↑((X a a).re * κ.K a b) : ℂ) := (Complex.ofReal_mul _ _).symm
  rw [hsum, Complex.zero_lt_real]
  obtain ⟨a, ha⟩ := κ.col_pos b
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (κ.nonneg i b))
    ⟨a, Finset.mem_univ a, mul_pos (hpos a) ha⟩

end CencovPetz.MarkovMorphism
