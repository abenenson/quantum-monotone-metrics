/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.UnitaryCovariance
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral coordinates of a faithful density matrix

The positive eigenvalues form a point of the classical simplex, and conjugating
by the eigenvector unitary reconstructs the original faithful state.
-/

noncomputable section

namespace PetzFullMetricFormula

open scoped MatrixOrder ComplexOrder

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzUnitaryCovariance

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The strictly positive, trace-normalized eigenvalues of a faithful density matrix. -/
def faithfulSpectrum (ρ : FaithfulDensity α) : Simplex α where
  p := ρ.property.1.isHermitian.eigenvalues
  pos := ρ.property.1.eigenvalues_pos
  sum_eq_one := by
    have h : (∑ i, Complex.ofReal (ρ.property.1.isHermitian.eigenvalues i)) = 1 :=
      ρ.property.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.property.2
    simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re h

/-- The unitary whose columns are the orthonormal eigenvectors of a faithful density. -/
def faithfulEigenvectorUnitary (ρ : FaithfulDensity α) : Matrix.unitaryGroup α ℂ :=
  ρ.property.1.isHermitian.eigenvectorUnitary

/-- The unitary eigenvectors reconstruct the faithful state from its diagonal spectrum. -/
theorem conjugateState_faithfulSpectrum (ρ : FaithfulDensity α) :
    conjugateState (faithfulEigenvectorUnitary ρ) (diagonalFaithful (faithfulSpectrum ρ)) = ρ := by
  apply Subtype.ext
  change (CPTPMap.ofUnitary (faithfulEigenvectorUnitary ρ)).map
    (diagonalMatrix (faithfulSpectrum ρ).p) = ρ.val
  have hDiagonal : diagonalMatrix (faithfulSpectrum ρ).p =
      Matrix.diagonal (RCLike.ofReal ∘ ρ.property.1.isHermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalMatrix, faithfulSpectrum]
    · simp [diagonalMatrix, hij]
  rw [unitary_apply, hDiagonal]
  exact ρ.property.1.isHermitian.spectral_theorem.symm

end PetzFullMetricFormula
