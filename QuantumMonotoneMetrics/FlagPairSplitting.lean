/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.FlagIsometry
import QuantumMonotoneMetrics.UnitaryCovariance

/-!
# Splitting a marked off-diagonal pair with a faithful binary flag

Tensoring with a faithful binary distribution sends a marked pair tangent to the
weighted sum of its copies in the two flag blocks. The two copies are orthogonal
at the resulting faithful diagonal state. The flag isometry then relates the
original pair coefficient to the coefficients of both copies.
-/

open scoped Kronecker MatrixOrder ComplexOrder

noncomputable section

namespace PetzFlagPairSplitting

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzFlagIsometry PetzUnitaryCovariance

/-- The faithful binary distribution with first mass `t`. -/
def binarySimplex (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Simplex (Fin 2) where
  p a := if a = 0 then t else 1 - t
  pos a := by split <;> linarith
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    change t + (1 - t) = 1
    ring

@[simp] private theorem binarySimplex_zero (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (binarySimplex t ht ht').p 0 = t := rfl

@[simp] private theorem binarySimplex_one (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (binarySimplex t ht ht').p 1 = 1 - t := rfl

variable {α : Type} [Fintype α]

/-- The product of a binary flag distribution and the input distribution. -/
def flagSimplex (p : Simplex α) (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Simplex (Fin 2 × α) where
  p a := (binarySimplex t ht ht').p a.1 * p.p a.2
  pos a := mul_pos ((binarySimplex t ht ht').pos a.1) (p.pos a.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, p.sum_eq_one, mul_one]
    exact (binarySimplex t ht ht').sum_eq_one

/-- In flag block zero, each input mass is multiplied by `t`. -/
@[simp] theorem flagSimplex_zero (p : Simplex α) (t : ℝ) (ht : 0 < t) (ht' : t < 1) (i : α) :
    (flagSimplex p t ht ht').p (0, i) = t * p.p i := rfl

/-- In flag block one, each input mass is multiplied by `1 - t`. -/
@[simp] theorem flagSimplex_one (p : Simplex α) (t : ℝ) (ht : 0 < t) (ht' : t < 1) (i : α) :
    (flagSimplex p t ht ht').p (1, i) = (1 - t) * p.p i := rfl

omit [Fintype α] in
/-- Distinct coordinates remain distinct within either flag block. -/
theorem flagPairNe (b : Fin 2) {i j : α} (hij : i ≠ j) : (b, i) ≠ (b, j) :=
  fun h ↦ hij (congrArg Prod.snd h)

variable [DecidableEq α]

/-- Preparing a faithful binary flag at a diagonal state gives the diagonal product state. -/
theorem prepare_flagState (p : Simplex α) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    mapFaithful (prepare (diagonalFaithful (binarySimplex t ht ht'))) (diagonalFaithful p)
      (prepare_posDef (diagonalFaithful (binarySimplex t ht ht')) (diagonalFaithful p)) =
    diagonalFaithful (flagSimplex p t ht ht') := by
  apply Subtype.ext
  change (prepare (diagonalFaithful (binarySimplex t ht ht'))).map (diagonalFaithful p).val =
    (diagonalFaithful (flagSimplex p t ht ht')).val
  rw [prepare_apply]
  ext ⟨a, i⟩ ⟨b, j⟩
  change diagonalMatrix (binarySimplex t ht ht').p a b * diagonalMatrix p.p i j =
    diagonalMatrix (flagSimplex p t ht ht').p (a, i) (b, j)
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [diagonalMatrix, flagSimplex, hab, hij]

/-- The actual preparation channel sends a pair tangent to its two weighted flag copies. -/
theorem prepare_pairTangent {i j : α} (hij : i ≠ j) (z : ℂ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) :
    mapTangent (prepare (diagonalFaithful (binarySimplex t ht ht'))) (pairTangent hij z) =
      t • pairTangent (flagPairNe 0 hij) z + (1 - t) • pairTangent (flagPairNe 1 hij) z := by
  apply Subtype.ext
  apply Subtype.ext
  change (prepare (diagonalFaithful (binarySimplex t ht ht'))).map (pairTangent hij z).val.val =
    t • (pairTangent (flagPairNe 0 hij) z).val.val +
      (1 - t) • (pairTangent (flagPairNe 1 hij) z).val.val
  rw [prepare_apply]
  ext ⟨a, x⟩ ⟨b, y⟩
  change diagonalMatrix (binarySimplex t ht ht').p a b * (pairTangent hij z).val.val x y = _
  simp only [pairTangent_val, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.single_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp [diagonalMatrix]

/-- The pair coefficient is the squared length of the pair tangent with unit real entry. -/
def pairCoefficient (G : MonotoneMetricFamily) (p : Simplex α) {i j : α} (hij : i ≠ j) : ℝ :=
  G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij 1)

/-- The two flag copies of a pair are orthogonal at the product state. -/
theorem metric_flagPairs_orthogonal (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) (t : ℝ) (ht : 0 < t) (ht' : t < 1) (z w : ℂ) :
    G.g (diagonalFaithful (flagSimplex p t ht ht'))
      (pairTangent (flagPairNe 0 hij) z) (pairTangent (flagPairNe 1 hij) w) = 0 :=
  metric_distinct_pairs_orthogonal G (flagSimplex p t ht ht')
    (flagPairNe 0 hij) (flagPairNe 1 hij) (by simp) (by simp) z w

/-- A faithful binary flag splits the pair coefficient with squared weights. -/
theorem pairCoefficient_flag (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    pairCoefficient G p hij =
      t ^ 2 * pairCoefficient G (flagSimplex p t ht ht') (flagPairNe 0 hij) +
        (1 - t) ^ 2 * pairCoefficient G (flagSimplex p t ht ht') (flagPairNe 1 hij) := by
  have h := metric_flag_sq G (diagonalFaithful (binarySimplex t ht ht')) (diagonalFaithful p)
    (pairTangent hij 1)
  rw [prepare_flagState, prepare_pairTangent] at h
  have h01 := metric_flagPairs_orthogonal G p hij t ht ht' 1 1
  have h10 := (G.symm _ (pairTangent (flagPairNe 1 hij) 1) (pairTangent (flagPairNe 0 hij) 1)).trans h01
  unfold pairCoefficient
  rw [← h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h01, h10]
  ring

end PetzFlagPairSplitting
