/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.ResolventSpectrum
import QuantumMonotoneMetrics.Recovery.ResolventEntrySums
import QuantumMonotoneMetrics.FaithfulSpectrum

/-! # Lifting scalar resolvent integrals to the finite-dimensional Petz metric -/

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace QuantumMonotoneMetrics

open PetzMetricConverse PetzPerspective PetzUnitaryCovariance PetzFullMetricFormula

variable {ι : Type} [Fintype ι] [hEq : DecidableEq ι]

/-- A scalar resolvent identity lifts to a diagonal faithful density by integrating
its finite sum over matrix entries. -/
theorem integrableOn_resolventQuadratic_diagonal
    (f w : ℝ → ℝ) (hf : ∀ t > 0, 0 < f t)
    (hi : ∀ t > 0, IntegrableOn (fun s ↦ w s / (t + s)) (Ioi 0))
    (he : ∀ t > 0, (∫ s in Ioi 0, w s / (t + s)) = (f t)⁻¹)
    (p : CencovPetz.Simplex ι) (X : Tangent ι) :
    IntegrableOn (fun s ↦ w s * resolventQuadratic (diagonalFaithful p).val X.val.val s) (Ioi 0) ∧
      (∫ s in Ioi 0, w s * resolventQuadratic (diagonalFaithful p).val X.val.val s) =
        metricForm f (diagonalFaithful p) X X := by
  let a (i j : ι) := (star (X.val.val i j) * X.val.val i j).re
  have hsum := integrate_diagonal_resolvent_sum f w hi he p.p p.pos a
  have hfun : (fun s ↦ w s * resolventQuadratic (diagonalFaithful p).val X.val.val s) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] (fun s ↦ w s * ∑ i, ∑ j, a i j / (p.p i + s * p.p j)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    rw [resolventQuadratic_diagonal p X.val.val (le_of_lt hs)]
  refine ⟨hsum.1.congr_fun_ae hfun.symm, ?_⟩
  rw [integral_congr_ae hfun, hsum.2, metricForm_diagonal f hf]

private theorem metricForm_eq_family (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hp : ∀ t > 0, 0 < f t) (hs : ∀ t > 0, f t = t * f (1 / t))
    (ρ : FaithfulDensity ι) (X : Tangent ι) :
    metricForm f ρ X X = (metricFamily f hf hp hs).g ρ X X := by
  have hChoice : hEq = Classical.decEq ι := Subsingleton.elim _ _
  subst hEq
  rfl

/-- A scalar resolvent identity lifts to any faithful state by unitary diagonalization. -/
theorem integrableOn_resolventQuadratic
    (f w : ℝ → ℝ) (hf : PosOperatorMonotone f) (hp : ∀ t > 0, 0 < f t)
    (hs : ∀ t > 0, f t = t * f (1 / t))
    (hi : ∀ t > 0, IntegrableOn (fun s ↦ w s / (t + s)) (Ioi 0))
    (he : ∀ t > 0, (∫ s in Ioi 0, w s / (t + s)) = (f t)⁻¹)
    (ρ : FaithfulDensity ι) (X : Tangent ι) :
    IntegrableOn (fun s ↦ w s * resolventQuadratic ρ.val X.val.val s) (Ioi 0) ∧
      (∫ s in Ioi 0, w s * resolventQuadratic ρ.val X.val.val s) = metricForm f ρ X X := by
  let U := faithfulEigenvectorUnitary ρ
  let p := faithfulSpectrum ρ
  let Y := conjugateTangent U⁻¹ X
  have hstate : conjugateState U⁻¹ ρ = diagonalFaithful p :=
    (congrArg (conjugateState U⁻¹) (conjugateState_faithfulSpectrum ρ).symm).trans
      (inverse_conjugateState U (diagonalFaithful p))
  have hdiag := integrableOn_resolventQuadratic_diagonal f w hp hi he p Y
  have hq : (fun s ↦ w s * resolventQuadratic (diagonalFaithful p).val Y.val.val s) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] (fun s ↦ w s * resolventQuadratic ρ.val X.val.val s) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs'
    have hsEq := congrArg
      (fun τ : FaithfulDensity ι ↦ resolventQuadratic τ.val Y.val.val s) hstate.symm
    exact congrArg (w s * ·) (hsEq.trans (resolventQuadratic_unitary U⁻¹ ρ X (le_of_lt hs')))
  refine ⟨hdiag.1.congr_fun_ae hq, ?_⟩
  rw [← integral_congr_ae hq, hdiag.2, ← hstate]
  simp only [metricForm_eq_family f hf hp hs]
  exact metric_unitary_sq (metricFamily f hf hp hs) U⁻¹ ρ X

end QuantumMonotoneMetrics
