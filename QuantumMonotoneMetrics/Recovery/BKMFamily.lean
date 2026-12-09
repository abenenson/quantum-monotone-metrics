/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.BKMChord
import QuantumMonotoneMetrics.Recovery.BKMRecovery

/-! # BKM Fisher information and sufficiency

Gao, Li, Marvian and Rouzé, Theorem 5.1 (arXiv:2302.02341v1), for the BKM metric
and faithful outputs. Sufficiency is equivalent to preservation of BKM Fisher
information, and the unrotated Petz channel works at any interval reference.
-/

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace BKMFisherFamily

open QuantumMonotoneMetrics PetzMetricConverse PetzKuboMori FaithfulRecovery

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The fixed-reference log-increment identity implies unrotated Petz recovery
of the endpoint state. -/
theorem petz_recovers_of_log_sub_eq_dual (Φ : CPTPMap ι κ ℂ) (ρ σ : FaithfulDensity ι)
    (hτ : (Φ.map ρ.val).PosDef) (hυ : (Φ.map σ.val).PosDef)
    (hlog : cfc Real.log σ.val - cfc Real.log ρ.val =
      Φ.map.dual (cfc Real.log (Φ.map σ.val) - cfc Real.log (Φ.map ρ.val))) :
    (recoveryChannel Φ ρ.property.1 hτ).map (Φ.map σ.val) = σ.val := by
  let X : Tangent ι := by
    refine ⟨⟨σ.val - ρ.val, σ.property.1.isHermitian.sub ρ.property.1.isHermitian⟩, ?_⟩
    change ((σ.val - ρ.val).trace).re = 0
    simp only [Matrix.trace_sub, σ.property.2, ρ.property.2, sub_self, Complex.zero_re]
  have heq := metric_eq_of_log_sub_eq_dual Φ ρ σ hτ hυ X rfl hlog
  have hX := petz_recovers_of_kuboMori_metric_eq Φ ρ hτ X heq
  change (recoveryChannel Φ ρ.property.1 hτ).map (Φ.map (σ.val - ρ.val)) = σ.val - ρ.val at hX
  rw [map_sub, map_sub, recoveryChannel_reference Φ ρ.property.1 hτ] at hX
  simpa only [sub_add_cancel] using congrArg (· + ρ.val) hX

/-- The BKM metric form agrees with the bundled normalized Kubo–Mori metric. -/
theorem metricForm_eq_kuboMoriMetric
    {γ : Type} [Fintype γ] [hEq : DecidableEq γ] (ρ : FaithfulDensity γ) (X : Tangent γ) :
    metricForm kuboMori ρ X X = kuboMoriMetric.val.g ρ X X := by
  have hChoice : hEq = Classical.decEq γ := Subsingleton.elim _ _
  subst hEq
  rfl

/-- The fixed-reference recovery form of Gao, Li, Marvian and Rouzé, Theorem 5.1
(arXiv:2302.02341v1), for BKM Fisher information. For a differentiable faithful model with faithful
outputs, preservation is equivalent to recovery by the unrotated Petz channel at any reference. -/
theorem fisher_preservation_iff_reference_recovery
    (Φ : CPTPMap ι κ ℂ) (ρ : ℝ → FaithfulDensity ι) (X : ℝ → Tangent ι)
    {a b o : ℝ} (ho : o ∈ Ioo a b) (hτ : ∀ t ∈ Ioo a b, (Φ.map (ρ t).val).PosDef)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (ρ s).val) (X t).val.val t) :
    (∀ t, ∀ ht : t ∈ Ioo a b, metricForm kuboMori (ρ t) (X t) (X t) =
      metricForm kuboMori (mapFaithful Φ (ρ t) (hτ t ht))
        (mapTangent Φ (X t)) (mapTangent Φ (X t))) ↔
    (∀ t ∈ Ioo a b,
      (recoveryChannel Φ (ρ o).property.1 (hτ o ho)).map (Φ.map (ρ t).val) = (ρ t).val) := by
  constructor
  · intro hpreserve t ht
    exact petz_recovers_of_log_sub_eq_dual Φ (ρ o) (ρ t) (hτ o ho) (hτ t ht)
      (log_sub_eq_dual_of_fisher_preservation Φ ρ X hτ hd hpreserve ho ht)
  · intro hrecovery t ht
    have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hloc : ∀ᶠ s in 𝓝 t,
        (recoveryChannel Φ (ρ o).property.1 (hτ o ho)).map (Φ.map (ρ s).val) = (ρ s).val :=
      hneigh.mono fun s hs ↦ hrecovery s hs
    simp only [metricForm_eq_kuboMoriMetric]
    exact metric_eq_of_locally_recovered_curve kuboMoriMetric.val Φ
      (recoveryChannel Φ (ρ o).property.1 (hτ o ho)) ρ (X t) (hd t ht) hloc (hτ t ht)

/-- The sufficiency form of Gao, Li, Marvian and Rouzé, Theorem 5.1 (arXiv:2302.02341v1).
For a differentiable faithful family with faithful outputs on a nonempty open interval,
one channel recovers the whole family if and only if BKM Fisher information is preserved. -/
theorem sufficient_iff_fisher_preservation
    (Φ : CPTPMap ι κ ℂ) (ρ : ℝ → FaithfulDensity ι) (X : ℝ → Tangent ι)
    {a b : ℝ} (hab : a < b) (hτ : ∀ t ∈ Ioo a b, (Φ.map (ρ t).val).PosDef)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (ρ s).val) (X t).val.val t) :
    (∃ R : CPTPMap κ ι ℂ, ∀ t ∈ Ioo a b, R.map (Φ.map (ρ t).val) = (ρ t).val) ↔
    (∀ t, ∀ ht : t ∈ Ioo a b, metricForm kuboMori (ρ t) (X t) (X t) =
      metricForm kuboMori (mapFaithful Φ (ρ t) (hτ t ht))
        (mapTangent Φ (X t)) (mapTangent Φ (X t))) := by
  constructor
  · rintro ⟨R, hR⟩ t ht
    have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hloc : ∀ᶠ s in 𝓝 t, R.map (Φ.map (ρ s).val) = (ρ s).val :=
      hneigh.mono fun s hs ↦ hR s hs
    simp only [metricForm_eq_kuboMoriMetric]
    exact metric_eq_of_locally_recovered_curve kuboMoriMetric.val Φ R ρ (X t) (hd t ht) hloc
      (hτ t ht)
  · intro hpreserve
    obtain ⟨o, ho⟩ := nonempty_Ioo.mpr hab
    exact ⟨recoveryChannel Φ (ρ o).property.1 (hτ o ho),
      (fisher_preservation_iff_reference_recovery Φ ρ X ho hτ hd).mp hpreserve⟩

end BKMFisherFamily
