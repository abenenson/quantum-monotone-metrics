/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.BKMScore

/-! # The inverse BKM response in an eigenbasis -/

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace BKMFisherFamily

open QuantumMonotoneMetrics PetzMetricConverse PetzKuboMori
open PetzUnitaryCovariance PetzFullMetricFormula

/-- The trace dual of conjugation by the inverse unitary conjugates by the unitary. -/
theorem dual_inverse_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Mat ι) :
    (CPTPMap.ofUnitary U⁻¹).map.dual M = U.val * M * star U.val := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  rw [← MatrixMap.Dual.trace_eq, unitary_apply]
  change (star U.val * A * star (star U.val) * M).trace = _
  rw [star_star]
  calc
    _ = (star U.val * (A * (U.val * M))).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * (U.val * M)) * star U.val).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Transporting a tangent to the eigenbasis gives the full inverse BKM response by
the logarithm's scalar divided differences, without choosing differentiable eigenvectors. -/
theorem inverseResponse_spectral
    {ι : Type} [Fintype ι] [hEq : DecidableEq ι] (ρ : FaithfulDensity ι) (X : Tangent ι) :
    let U := faithfulEigenvectorUnitary ρ
    let p := faithfulSpectrum ρ
    let Y := conjugateTangent U⁻¹ X
    inverseResponse ρ.val X.val.val = (CPTPMap.ofUnitary U⁻¹).map.dual
      (Matrix.of fun i j ↦ (logDividedDifference (p.p i) (p.p j) : ℂ) * Y.val.val i j) := by
  have hEqChoice : hEq = Classical.decEq ι := Subsingleton.elim _ _
  subst hEq
  classical
  let U := faithfulEigenvectorUnitary ρ
  let p := faithfulSpectrum ρ
  let Y := conjugateTangent U⁻¹ X
  have he : conjugateState U⁻¹ ρ = diagonalFaithful p := by
    exact (congrArg (conjugateState U⁻¹) (conjugateState_faithfulSpectrum ρ).symm).trans
      (inverse_conjugateState U (diagonalFaithful p))
  let G := metricFamily kuboMori kuboMori_operatorMonotone (fun _ ↦ kuboMori_pos)
    (fun _ ↦ kuboMori_symmetric)
  have h := inverseResponse_eq_dual_of_metric_eq (CPTPMap.ofUnitary U⁻¹) ρ
    (unitary_posDef U⁻¹ ρ) X (metric_unitary_sq G U⁻¹ ρ X).symm
  have hs : ((CPTPMap.ofUnitary U⁻¹).map ρ.val) = (diagonalFaithful p).val :=
    congrArg Subtype.val he
  rw [hs] at h
  refine h.trans (congrArg _ ?_)
  ext i j
  exact kuboMori_inverse_response_diagonal p Y.val.val i j

/-- The state-weighted trace of the inverse BKM response vanishes on every tangent. -/
theorem trace_mul_inverseResponse_eq_zero
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FaithfulDensity ι) (X : Tangent ι) :
    (ρ.val * inverseResponse ρ.val X.val.val).trace = 0 := by
  let U := faithfulEigenvectorUnitary ρ
  let p := faithfulSpectrum ρ
  let Y := conjugateTangent U⁻¹ X
  have he : conjugateState U⁻¹ ρ = diagonalFaithful p :=
    (congrArg (conjugateState U⁻¹) (conjugateState_faithfulSpectrum ρ).symm).trans
      (inverse_conjugateState U (diagonalFaithful p))
  rw [inverseResponse_spectral, ← MatrixMap.Dual.trace_eq]
  change (((CPTPMap.ofUnitary U⁻¹).map ρ.val) *
    (Matrix.of fun i j ↦ (logDividedDifference (p.p i) (p.p j) : ℂ) * Y.val.val i j)).trace = 0
  rw [show (CPTPMap.ofUnitary U⁻¹).map ρ.val = (diagonalFaithful p).val
    from congrArg Subtype.val he]
  refine Eq.trans ?_ (tangent_trace_eq_zero Y)
  have hdiag : (diagonalFaithful p).val = diagonal (fun i ↦ (p.p i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalFaithful, diagonalMatrix]
    · simp [diagonalFaithful, diagonalMatrix, h]
  rw [hdiag]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_mul, logDividedDifference, (p.pos i).ne']

end BKMFisherFamily
