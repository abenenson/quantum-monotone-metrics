/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import CencovPetz.CencovFinite
import QuantumMonotoneMetrics.StateMetric
import QuantumMonotoneMetrics.RectangularMarkovChannel

/-!
# The Fisher restriction of a quantum monotone metric

The rectangular Kraus lift intertwines the classical and quantum state and tangent maps
on diagonals. Pull back quantum contractivity along these embeddings and use Čencov's
finite classification. A single qubit tangent fixes the common scale.

## Main results

* `map_diagonalFaithful` and `map_diagonalTangent` are the typed pushforward identities.
* `diagonal_eq_smul_fisher` gives the common Fisher multiple across all finite alphabets.
* `diagonal_eq_fisher` gives equality at the binary normalization.
-/

open scoped MatrixOrder ComplexOrder

noncomputable section

namespace QuantumMonotoneMetrics

open CencovPetz

section Pushforward

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

omit [Fintype α] in
private theorem diagonalMatrix_eq [DecidableEq α] (x : α → ℝ) :
    diagonalMatrix x = Matrix.diagonal (fun i ↦ (x i : ℂ)) := by
  unfold diagonalMatrix
  exact congrArg
    (fun inst : DecidableEq α ↦ @Matrix.diagonal α ℂ inst _ (fun i ↦ (x i : ℂ)))
    (Subsingleton.elim _ _)

private theorem map_diagonalReal [DecidableEq α] [DecidableEq β]
    (κ : MarkovMorphism α β) (x : α → ℝ) :
    κ.toCPTPMap.map (diagonalMatrix x) = diagonalMatrix (fun b ↦ ∑ a, x a * κ.K a b) := by
  rw [diagonalMatrix_eq, κ.toCPTPMap_apply_diagonal, diagonalMatrix_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

/-- Pushing a faithful diagonal state through the bundled lift gives the classical pushforward. -/
theorem map_diagonalFaithful [DecidableEq α] [DecidableEq β]
    (κ : MarkovMorphism α β) (p : Simplex α) :
    mapFaithful κ.toCPTPMap (diagonalFaithful p)
        (κ.toCPTPMap_posDef (diagonalFaithful p).property.1) =
      diagonalFaithful (κ.pushforward p) :=
  Subtype.ext (map_diagonalReal κ p.p)

/-- Pushing a diagonal tangent through the bundled lift gives the classical pushforward. -/
theorem map_diagonalTangent [DecidableEq α] [DecidableEq β]
    (κ : MarkovMorphism α β) (u : tangentSpace (α := α)) :
    mapTangent κ.toCPTPMap (diagonalTangent u) = diagonalTangent (κ.tangentPushforward u) :=
  Subtype.ext (Subtype.ext (map_diagonalReal κ (u : α → ℝ)))

end Pushforward

variable {α : Type} [Fintype α]

/-- Pull back any quantum monotone metric family along the diagonal embeddings. -/
def diagonalRestriction (G : MonotoneMetricFamily) :
    CencovPetz.MonotoneMetricFamily where
  g p := (G.g (diagonalFaithful p)).comp diagonalTangent diagonalTangent
  symm p u v := G.symm (diagonalFaithful p) (diagonalTangent u) (diagonalTangent v)
  pos p u hu := G.pos (diagonalFaithful p) (diagonalTangent u) (fun h ↦
    hu (diagonalTangent_injective (h.trans diagonalTangent.map_zero.symm)))
  monotone := by
    intro α β _ _ κ p u
    classical
    simpa only [map_diagonalFaithful, map_diagonalTangent, LinearMap.BilinForm.comp_apply] using
      G.monotone κ.toCPTPMap (diagonalFaithful p) (diagonalTangent u)
        (κ.toCPTPMap_posDef (diagonalFaithful p).property.1)

/-- The diagonal restriction is one common multiple of Fisher across all finite alphabets. -/
theorem diagonal_eq_smul_fisher (G : MonotoneMetricFamily)
    (p : Simplex α) (u v : tangentSpace (α := α)) :
    G.g (diagonalFaithful p) (diagonalTangent u) (diagonalTangent v) =
      (diagonalRestriction G).uniformScalar 2 (by decide) * fisherBilin p u v :=
  (diagonalRestriction G).eq_smul_fisher p u v

/-- The maximally mixed qubit, used to fix the Fisher scale. -/
def binaryUniform : FaithfulDensity (Fin 2) :=
  diagonalFaithful (Simplex.uniform (α := Fin 2))

/-- The qubit tangent with diagonal entries 1 and -1. -/
def binaryDifference : Tangent (Fin 2) :=
  diagonalTangent (TangentFin.Basis.dij 0 1)

/-- The binary state has the underlying matrix I/2. -/
theorem binaryUniform_matrix :
    binaryUniform.val = (1 / 2 : ℝ) • (1 : Mat (Fin 2)) := by
  change diagonalMatrix (Simplex.uniform (α := Fin 2)).p = _
  rw [diagonalMatrix_eq]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.diagonal_apply_eq, Complex.real_smul]
  · simp [h]

/-- The binary tangent has precisely the two diagonal entries 1 and -1. -/
theorem binaryDifference_matrix :
    binaryDifference.val.val = Matrix.diagonal ![(1 : ℂ), -1] := by
  change diagonalMatrix (TangentFin.Basis.dij (n := 2) 0 1 : Fin 2 → ℝ) = _
  rw [diagonalMatrix_eq]
  congr 1
  funext i
  fin_cases i <;> simp [TangentFin.Basis.e]

/-- The binary anchor is nonzero. -/
theorem binaryDifference_ne_zero : binaryDifference ≠ 0 := by
  intro h
  have hEntry := congrArg (fun x : Tangent (Fin 2) ↦ x.val.val 0 0) h
  change binaryDifference.val.val 0 0 = 0 at hEntry
  rw [binaryDifference_matrix] at hEntry
  norm_num at hEntry

/-- The single common scale is one fourth of the squared length of the binary tangent. -/
theorem uniformScalar_eq_binary (G : MonotoneMetricFamily) :
    (diagonalRestriction G).uniformScalar 2 (by decide) =
      G.g binaryUniform binaryDifference binaryDifference / 4 := by
  change G.g binaryUniform binaryDifference binaryDifference / (2 * (Fintype.card (Fin 2) : ℝ)) =
    G.g binaryUniform binaryDifference binaryDifference / 4
  norm_num

/-- Positive definiteness of the quantum metric makes the common Fisher scale positive. -/
theorem uniformScalar_pos (G : MonotoneMetricFamily) :
    0 < (diagonalRestriction G).uniformScalar 2 (by decide) := by
  rw [uniformScalar_eq_binary]
  exact div_pos (G.pos binaryUniform binaryDifference binaryDifference_ne_zero) (by norm_num)

/-- Under binary normalization, the diagonal quantum metric is the ordinary Fisher metric. -/
theorem diagonal_eq_fisher (G : MonotoneMetricFamily)
    (h : G.g binaryUniform binaryDifference binaryDifference = 4)
    (p : Simplex α) (u v : tangentSpace (α := α)) :
    G.g (diagonalFaithful p) (diagonalTangent u) (diagonalTangent v) = fisherBilin p u v := by
  rw [diagonal_eq_smul_fisher, uniformScalar_eq_binary, h]
  norm_num

end QuantumMonotoneMetrics
