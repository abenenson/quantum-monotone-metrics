/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.BKMSpectralScore
import QuantumMonotoneMetrics.Recovery.MatrixLogDerivative

/-! # Pointwise BKM equality preserves faithful relative entropy along a state curve -/

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

noncomputable section

namespace BKMFisherFamily

open QuantumMonotoneMetrics PetzMetricConverse PetzKuboMori
open PetzUnitaryCovariance PetzFullMetricFormula
open MatrixLogLoewner

private theorem logSlope_eq (x y : ℝ) : logSlope x y = logDividedDifference x y := by
  by_cases h : x = y
  · subst y
    simp [logSlope, logDividedDifference]
  · rw [logSlope, ite_eq_right (Ne.symm h), logDividedDifference, ite_eq_right h,
      ← neg_div_neg_eq (Real.log y - Real.log x) (y - x), neg_sub, neg_sub]

/-- The derivative of the matrix logarithm on faithful states acts on each tangent
by the inverse Kubo–Mori response. -/
theorem logDerivative_eq_inverseResponse
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FaithfulDensity ι) (X : Tangent ι) :
    logDerivative ρ.property.1.isHermitian X.val.val = inverseResponse ρ.val X.val.val := by
  let U := faithfulEigenvectorUnitary ρ
  let p := faithfulSpectrum ρ
  let Y := conjugateTangent U⁻¹ X
  let E := Unitary.conjStarAlgAut ℂ (Mat ι) U
  rw [inverseResponse_spectral, dual_inverse_unitary]
  change logDerivative ρ.property.1.isHermitian X.val.val = E
    (Matrix.of fun i j ↦ (logDividedDifference (p.p i) (p.p j) : ℂ) * Y.val.val i j)
  have hy : E.symm X.val.val = Y.val.val := by
    change star U.val * X.val.val * U.val = (CPTPMap.ofUnitary U⁻¹).map X.val.val
    rw [unitary_apply]
    change _ = star U.val * X.val.val * star (star U.val)
    rw [star_star]
  have hm : E.symm (logDerivative ρ.property.1.isHermitian X.val.val) =
      Matrix.of (fun i j ↦ (logDividedDifference (p.p i) (p.p j) : ℂ) * Y.val.val i j) := by
    ext i j
    have he := logDerivative_eigenbasis_entry ρ.property.1.isHermitian X.val.val i j
    change E.symm (logDerivative ρ.property.1.isHermitian X.val.val) i j =
      (logSlope (p.p i) (p.p j) : ℂ) * E.symm X.val.val i j at he
    simpa only [logSlope_eq, hy, Matrix.of_apply] using he
  exact (E.apply_symm_apply _).symm.trans (congrArg E hm)

/-- Pointwise BKM preservation on a differentiable faithful model identifies all log
increments under the one fixed trace-dual channel, for every interval reference. -/
theorem log_sub_eq_dual_of_fisher_preservation
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ : ℝ → FaithfulDensity ι) (X : ℝ → Tangent ι)
    {a b : ℝ} (hτ : ∀ t ∈ Ioo a b, (Φ.map (ρ t).val).PosDef)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (ρ s).val) (X t).val.val t)
    (hX : ∀ t, ∀ ht : t ∈ Ioo a b, metricForm kuboMori (ρ t) (X t) (X t) =
      metricForm kuboMori (mapFaithful Φ (ρ t) (hτ t ht)) (mapTangent Φ (X t)) (mapTangent Φ (X t)))
    {o θ : ℝ} (ho : o ∈ Ioo a b) (hθ : θ ∈ Ioo a b) :
    cfc Real.log (ρ θ).val - cfc Real.log (ρ o).val =
      Φ.map.dual (cfc Real.log (Φ.map (ρ θ).val) - cfc Real.log (Φ.map (ρ o).val)) := by
  apply log_sub_eq_dual_of_metric_eq Φ ρ X hτ hX _ _ ho hθ
  · intro t ht
    have hp : ∀ᶠ s in 𝓝 t, (ρ s).val.PosDef := Filter.Eventually.of_forall fun s ↦ (ρ s).property.1
    exact (hasDerivAt_log_curve (hd t ht) hp).congr_deriv
      (logDerivative_eq_inverseResponse (ρ t) (X t))
  · intro t ht
    let L := (Φ.map.restrictScalars ℝ).toContinuousLinearMap
    have hdout : HasDerivAt (fun s ↦ Φ.map (ρ s).val) (Φ.map (X t).val.val) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hp : ∀ᶠ s in 𝓝 t, (Φ.map (ρ s).val).PosDef :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hτ s hs
    exact (hasDerivAt_log_curve hdout hp).congr_deriv
      (logDerivative_eq_inverseResponse (mapFaithful Φ (ρ t) (hτ t ht)) (mapTangent Φ (X t)))

/-- The faithful Umegaki trace expression for every pair from the curve is preserved. -/
theorem trace_log_sub_eq_of_fisher_preservation
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ : ℝ → FaithfulDensity ι) (X : ℝ → Tangent ι)
    {a b : ℝ} (hτ : ∀ t ∈ Ioo a b, (Φ.map (ρ t).val).PosDef)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (ρ s).val) (X t).val.val t)
    (hX : ∀ t, ∀ ht : t ∈ Ioo a b, metricForm kuboMori (ρ t) (X t) (X t) =
      metricForm kuboMori (mapFaithful Φ (ρ t) (hτ t ht)) (mapTangent Φ (X t)) (mapTangent Φ (X t)))
    {o θ : ℝ} (ho : o ∈ Ioo a b) (hθ : θ ∈ Ioo a b) :
    ((ρ θ).val * (cfc Real.log (ρ θ).val - cfc Real.log (ρ o).val)).trace =
      (Φ.map (ρ θ).val * (cfc Real.log (Φ.map (ρ θ).val) - cfc Real.log (Φ.map (ρ o).val))).trace :=
  trace_log_sub_eq_of_dual Φ _ _ (log_sub_eq_dual_of_fisher_preservation Φ ρ X hτ hd hX ho hθ)

end BKMFisherFamily
