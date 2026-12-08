/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.CPTPMetricConverse
import QuantumMonotoneMetrics.FullMetricFormula

/-! # The converse of the finite quantum metric classification -/

noncomputable section

namespace PetzMetricConverse

open QuantumMonotoneMetrics PetzPerspective PetzHomogeneousPairKernel PetzFullMetricFormula
open PetzUnitaryCovariance

/-- The metric built from a normalized response recovers that response at each positive ratio. -/
theorem metricFamily_pairResponse (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t)) (hf1 : f 1 = 1)
    {t : ℝ} (ht : 0 < t) :
    pairResponse (metricFamily f hf hfpos hsymm) t ht = f t :=
  (pairResponse_unique_of_binary_formula (metricFamily f hf hfpos hsymm)
    (metricFamily_normalized f hf hfpos hsymm hf1) f hsymm
    (fun p A ↦ metricFamily_diagonal f hf hfpos hsymm p A A) t ht).symm

/-- Every positive normalized symmetric operator-monotone response is realized by a
binary-normalized metric that contracts under rectangular CPTP maps with faithful output. -/
theorem exists_metricFamily_of_operatorMonotone (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t)) (hf1 : f 1 = 1) :
    ∃ G : MonotoneMetricFamily, G.g binaryUniform binaryDifference binaryDifference = 4 ∧
      ∀ t : ℝ, ∀ ht : 0 < t, pairResponse G t ht = f t :=
  ⟨metricFamily f hf hfpos hsymm, metricFamily_normalized f hf hfpos hsymm hf1,
    fun _ ht ↦ metricFamily_pairResponse f hf hfpos hsymm hf1 ht⟩

/-- The constructed metric has the response formula in every faithful state's eigenbasis. -/
theorem metricFamily_eq_eigenbasis {α : Type} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (hf : PosOperatorMonotone f) (hfpos : ∀ t > 0, 0 < f t)
    (hsymm : ∀ t > 0, f t = t * f (1 / t)) (hf1 : f 1 = 1)
    (ρ : FaithfulDensity α) (A B : Tangent α) :
    let p := faithfulSpectrum ρ
    let U := faithfulEigenvectorUnitary ρ
    let A' := conjugateTangent U⁻¹ A
    let B' := conjugateTangent U⁻¹ B
    (metricFamily f hf hfpos hsymm).g ρ A B =
      ∑ i, ∑ j, (star (A'.val.val i j) * B'.val.val i j).re / (p.p j * f (p.p i / p.p j)) := by
  simpa only [metricFamily_pairResponse f hf hfpos hsymm hf1] using
    metric_eq_sum_pairResponse (metricFamily f hf hfpos hsymm)
      (metricFamily_normalized f hf hfpos hsymm hf1) ρ A B

end PetzMetricConverse
