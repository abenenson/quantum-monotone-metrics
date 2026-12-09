/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.ResolventMetricIntegrals
import QuantumMonotoneMetrics.Recovery.ResolventEquality
import QuantumMonotoneMetrics.Recovery.ScalarResolventIntegrals
import QuantumMonotoneMetrics.Examples.KuboMori
import QuantumMonotoneMetrics.Recovery.PetzRecovery

/-! # Recovering a tangent from equality in the BKM metric -/

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace QuantumMonotoneMetrics

open PetzPerspective PetzMetricConverse PetzKuboMori FaithfulRecovery

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def bkmWeight (s : ℝ) : ℝ := (1 + s)⁻¹

private def geometricWeight (s : ℝ) : ℝ := (Real.pi * Real.sqrt s)⁻¹

private theorem bkm_weight_identity {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s ↦ bkmWeight s / (x + s)) (Ioi 0) ∧
      (∫ s in Ioi 0, bkmWeight s / (x + s)) = (kuboMori x)⁻¹ := by
  have hfun : (fun s ↦ bkmWeight s / (x + s)) = (fun s ↦ ((1 + s) * (x + s))⁻¹) := by
    funext s
    rw [bkmWeight, div_eq_mul_inv, _root_.mul_inv_rev (1 + s) (x + s)]
    exact mul_comm _ _
  rw [hfun]
  obtain ⟨hi, he⟩ := bkm_resolvent_integral hx
  refine ⟨hi, he.trans ?_⟩
  by_cases h : x = 1
  · simp [h]
  · rw [ite_eq_right h, kuboMori_of_ne_one hx h, inv_div]

private theorem geometric_weight_identity {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s ↦ geometricWeight s / (x + s)) (Ioi 0) ∧
      (∫ s in Ioi 0, geometricWeight s / (x + s)) = (Real.sqrt x)⁻¹ := by
  have hfun : (fun s ↦ geometricWeight s / (x + s)) =
      (fun s ↦ (Real.pi * Real.sqrt s * (x + s))⁻¹) := by
    funext s
    rw [geometricWeight, div_eq_mul_inv, _root_.mul_inv_rev (Real.pi * Real.sqrt s) (x + s)]
    exact mul_comm _ _
  rw [hfun]
  exact geometric_resolvent_integral hx

private theorem bkm_integral (ρ : FaithfulDensity ι) (X : Tangent ι) :
    IntegrableOn (fun s ↦ bkmWeight s * resolventQuadratic ρ.val X.val.val s) (Ioi 0) ∧
      (∫ s in Ioi 0, bkmWeight s * resolventQuadratic ρ.val X.val.val s) =
        metricForm kuboMori ρ X X :=
  integrableOn_resolventQuadratic kuboMori bkmWeight kuboMori_operatorMonotone
    (fun _ ↦ kuboMori_pos) (fun _ ↦ kuboMori_symmetric)
    (fun _ hx ↦ (bkm_weight_identity hx).1) (fun _ hx ↦ (bkm_weight_identity hx).2) ρ X

private theorem geometric_integral (ρ : FaithfulDensity ι) (X : Tangent ι) :
    IntegrableOn (fun s ↦ geometricWeight s * resolventQuadratic ρ.val X.val.val s) (Ioi 0) ∧
      (∫ s in Ioi 0, geometricWeight s * resolventQuadratic ρ.val X.val.val s) =
        metricForm Real.sqrt ρ X X :=
  integrableOn_resolventQuadratic Real.sqrt geometricWeight sqrt_operatorMonotone
    (fun _ ↦ Real.sqrt_pos.mpr) sqrt_symmetric
    (fun _ hx ↦ (geometric_weight_identity hx).1) (fun _ hx ↦ (geometric_weight_identity hx).2) ρ X

/-- Equality in the BKM metric at a faithful state recovers the tangent with the
unrotated Petz map at that state. -/
theorem petz_recovers_of_kuboMori_metric_eq (Φ : CPTPMap ι κ ℂ) (ρ : FaithfulDensity ι)
    (hτ : (Φ.map ρ.val).PosDef) (X : Tangent ι)
    (hEq : metricForm kuboMori ρ X X =
      metricForm kuboMori (mapFaithful Φ ρ hτ) (mapTangent Φ X) (mapTangent Φ X)) :
    (recoveryChannel Φ ρ.property.1 hτ).map (Φ.map X.val.val) = X.val.val := by
  let τ := mapFaithful Φ ρ hτ
  let Y := mapTangent Φ X
  let D := resolventDeficit Φ ρ.val X.val.val
  have hD (s : ℝ) (hs : 0 < s) : 0 ≤ D s :=
    resolventDeficit_nonneg Φ ρ.val X.val.val ρ.property.1 hτ hs.le
  have hsplit (w : ℝ → ℝ) : (fun s ↦ w s * D s) =
      (fun s ↦ w s * resolventQuadratic ρ.val X.val.val s -
        w s * resolventQuadratic τ.val Y.val.val s) := by
    funext s
    exact mul_sub _ _ _
  have hBkmIn := bkm_integral ρ X
  have hBkmOut := bkm_integral τ Y
  have hBkmWeight : (fun s ↦ D s / (1 + s)) = (fun s ↦ bkmWeight s * D s) := by
    funext s
    simp only [bkmWeight, div_eq_mul_inv, mul_comm]
  have hBkmI : IntegrableOn (fun s ↦ D s / (1 + s)) (Ioi 0) := by
    rw [hBkmWeight, hsplit]
    exact hBkmIn.1.sub hBkmOut.1
  have hBkmZero : (∫ s in Ioi 0, D s / (1 + s)) = 0 := by
    rw [hBkmWeight, hsplit, integral_sub hBkmIn.1 hBkmOut.1, hBkmIn.2, hBkmOut.2]
    exact sub_eq_zero.mpr hEq
  have hGeoZero := setIntegral_mul_resolventDefect_eq_zero hD hBkmI hBkmZero geometricWeight
  have hGeoIn := geometric_integral ρ X
  have hGeoOut := geometric_integral τ Y
  rw [hsplit, integral_sub hGeoIn.1 hGeoOut.1, hGeoIn.2, hGeoOut.2, sub_eq_zero] at hGeoZero
  simp only [geometric_metricForm] at hGeoZero
  exact (metric_eq_iff_recovered Φ ρ hτ X.val.val X.val.property).mp hGeoZero

end QuantumMonotoneMetrics
