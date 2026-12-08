/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.StateMetric

/-!
# Metric invariance on recoverable tangent directions

For a contractive metric, two channels which recover the base state and two chosen
tangents preserve the metric pairing of those tangents. Recovery can hold on this
part of the tangent space even when the round trip loses information elsewhere.
-/

noncomputable section

namespace QuantumMonotoneMetrics.MonotoneMetricFamily

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
private theorem map_add_tangent (Φ : CPTPMap α β ℂ) (A B : Tangent α) :
    mapTangent Φ (A + B) = mapTangent Φ A + mapTangent Φ B :=
  Subtype.ext (Subtype.ext (Φ.map.map_add A.val.val B.val.val))

/-- Two channels which recover a faithful state and one tangent preserve its squared length. -/
theorem metric_map_sq_of_recover (G : MonotoneMetricFamily)
    (Φ : CPTPMap α β ℂ) (Ψ : CPTPMap β α ℂ) (ρ : FaithfulDensity α) (σ : FaithfulDensity β)
    (hΦ : Φ.map ρ.val = σ.val) (hΨ : Ψ.map σ.val = ρ.val) (A : Tangent α)
    (hA : mapTangent Ψ (mapTangent Φ A) = A) :
    G.g σ (mapTangent Φ A) (mapTangent Φ A) = G.g ρ A A := by
  have hΦpos := hΦ.symm ▸ σ.property.1
  have hΨpos := hΨ.symm ▸ ρ.property.1
  have hforward : mapFaithful Φ ρ hΦpos = σ := Subtype.ext hΦ
  have hback : mapFaithful Ψ σ hΨpos = ρ := Subtype.ext hΨ
  apply le_antisymm
  · simpa only [hforward] using G.monotone Φ ρ A hΦpos
  · simpa only [hback, hA] using G.monotone Ψ σ (mapTangent Φ A) hΨpos

/-- Recovering the state and two tangent directions preserves their real bilinear pairing. -/
theorem metric_map_eq_of_recover (G : MonotoneMetricFamily)
    (Φ : CPTPMap α β ℂ) (Ψ : CPTPMap β α ℂ) (ρ : FaithfulDensity α) (σ : FaithfulDensity β)
    (hΦ : Φ.map ρ.val = σ.val) (hΨ : Ψ.map σ.val = ρ.val) (A B : Tangent α)
    (hA : mapTangent Ψ (mapTangent Φ A) = A) (hB : mapTangent Ψ (mapTangent Φ B) = B) :
    G.g σ (mapTangent Φ A) (mapTangent Φ B) = G.g ρ A B := by
  have hsum : mapTangent Ψ (mapTangent Φ (A + B)) = A + B := by
    rw [map_add_tangent, map_add_tangent, hA, hB]
  have hAA := G.metric_map_sq_of_recover Φ Ψ ρ σ hΦ hΨ A hA
  have hBB := G.metric_map_sq_of_recover Φ Ψ ρ σ hΦ hΨ B hB
  have hAB := G.metric_map_sq_of_recover Φ Ψ ρ σ hΦ hΨ (A + B) hsum
  rw [map_add_tangent] at hAB
  simp only [map_add, LinearMap.add_apply] at hAB
  rw [G.symm σ (mapTangent Φ B) (mapTangent Φ A), G.symm ρ B A] at hAB
  linarith

end QuantumMonotoneMetrics.MonotoneMetricFamily
