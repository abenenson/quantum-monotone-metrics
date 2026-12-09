/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.GeometricMetric
import QuantumMonotoneMetrics.Recovery.GeometricTraceNorm

/-! # Quantitative recovery for the geometric quantum Fisher metric

Gao, Li, Marvian and Rouzé call the square-root-response metric the ½-metric
(arXiv:2302.02341v1, Eq. 3.8 and Theorem 4.10).
-/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace FaithfulRecovery

open QuantumMonotoneMetrics PetzMetricConverse

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Metric and squared full trace-norm bounds for the unrotated Petz recovery error.
In particular the theorem holds for traceless Hermitian state tangents. -/
theorem recovery_defect (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι)
    (hτ : (Φ.map σ.val).PosDef) (X : Mat ι) (hX : X.IsHermitian) :
    let Y := Φ.map X
    let E := X - (recoveryChannel Φ σ.property.1 hτ).map Y
    E.traceNorm ^ 2 ≤ geometricPairing σ.val E E ∧
      geometricPairing σ.val E E ≤
        geometricPairing σ.val X X - geometricPairing (Φ.map σ.val) Y Y := by
  let R := recoveryChannel Φ σ.property.1 hτ
  let Y := Φ.map X
  let Z := R.map Y
  have hY : Y.IsHermitian := Φ.toPTPMap.toPMap.pos.IsHermitianPreserving hX
  have hZ : Z.IsHermitian := R.toPTPMap.toPMap.pos.IsHermitianPreserving hY
  have hReference : R.map (Φ.map σ.val) = σ.val := recoveryChannel_reference Φ σ.property.1 hτ
  have hFaithful : (R.map (Φ.map σ.val)).PosDef := by
    rw [hReference]
    exact σ.property.1
  have hContract : geometricPairing σ.val Z Z ≤ geometricPairing (Φ.map σ.val) Y Y := by
    have h := geometricPairing_monotone R (mapFaithful Φ σ hτ) Y hY hFaithful
    change geometricPairing (R.map (Φ.map σ.val)) Z Z ≤
      geometricPairing (Φ.map σ.val) Y Y at h
    rwa [hReference] at h
  exact ⟨traceNorm_sq_le_geometricPairing _ _ σ.property.1 σ.property.2 (hX.sub hZ),
    recovery_defect_of_contraction Φ σ.property.1 hτ X hContract⟩

/-- Gao, Li, Marvian and Rouzé, Theorem 4.10 (arXiv:2302.02341v1), on state tangents
at a faithful reference with faithful output, using the unrotated Petz map. -/
theorem tangent_recovery_defect (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι)
    (hτ : (Φ.map σ.val).PosDef) (X : Tangent ι) :
    let τ := mapFaithful Φ σ hτ
    let Y := mapTangent Φ X
    let E := X - mapTangent (recoveryChannel Φ σ.property.1 hτ) Y
    E.val.val.traceNorm ^ 2 ≤ metricForm Real.sqrt σ E E ∧
      metricForm Real.sqrt σ E E ≤ metricForm Real.sqrt σ X X - metricForm Real.sqrt τ Y Y := by
  simp only [geometric_metricForm]
  exact recovery_defect Φ σ hτ X.val.val X.val.property

/-- Preservation of the geometric metric is equivalent to exact unrotated Petz recovery. -/
theorem metric_eq_iff_recovered (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι)
    (hτ : (Φ.map σ.val).PosDef) (X : Mat ι) (hX : X.IsHermitian) :
    geometricPairing σ.val X X = geometricPairing (Φ.map σ.val) (Φ.map X) (Φ.map X) ↔
      (recoveryChannel Φ σ.property.1 hτ).map (Φ.map X) = X := by
  let Y := Φ.map X
  let Z := (recoveryChannel Φ σ.property.1 hτ).map Y
  change geometricPairing σ.val X X = geometricPairing (Φ.map σ.val) Y Y ↔ Z = X
  constructor
  · intro hEq
    have hDefect := recovery_defect Φ σ hτ X hX
    have h := hDefect.1.trans hDefect.2
    change (X - Z).traceNorm ^ 2 ≤
      geometricPairing σ.val X X - geometricPairing (Φ.map σ.val) Y Y at h
    rw [hEq, sub_self] at h
    have hZero : (X - Z).traceNorm ^ 2 = 0 := le_antisymm h (sq_nonneg _)
    exact (sub_eq_zero.mp ((Matrix.traceNorm_zero_iff _).mp (sq_eq_zero_iff.mp hZero))).symm
  · intro h
    have hAdj := geometricPairing_adjoint Φ σ.property.1 hτ X Y
    change geometricPairing σ.val X Z = geometricPairing (Φ.map σ.val) Y Y at hAdj
    rwa [h] at hAdj

private theorem state_error_eq (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι)
    (hτ : (Φ.map σ.val).PosDef) (ρ : Mat ι) :
    (ρ - σ.val) - (recoveryChannel Φ σ.property.1 hτ).map (Φ.map (ρ - σ.val)) =
      ρ - (recoveryChannel Φ σ.property.1 hτ).map (Φ.map ρ) := by
  rw [map_sub, map_sub, recoveryChannel_reference Φ σ.property.1 hτ]
  abel

/-- The geometric pairing defect of a Hermitian state difference bounds the squared trace-norm
state error. On density-matrix differences, `geometric_metricForm` identifies the pairings with
the square-root-response metric on tangents. -/
theorem state_recovery_error_le (Φ : CPTPMap ι κ ℂ) (σ : FaithfulDensity ι)
    (hτ : (Φ.map σ.val).PosDef) (ρ : Mat ι) (hρ : ρ.IsHermitian) :
    let X := ρ - σ.val
    let Y := Φ.map X
    (ρ - (recoveryChannel Φ σ.property.1 hτ).map (Φ.map ρ)).traceNorm ^ 2 ≤
      geometricPairing σ.val X X - geometricPairing (Φ.map σ.val) Y Y := by
  have h := recovery_defect Φ σ hτ (ρ - σ.val) (hρ.sub σ.property.1.isHermitian)
  have hh := h.1.trans h.2
  rwa [state_error_eq Φ σ hτ ρ] at hh

end FaithfulRecovery
