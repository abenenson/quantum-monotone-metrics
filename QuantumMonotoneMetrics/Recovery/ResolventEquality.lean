/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Vanishing of a positive-weighted resolvent deficit -/

open MeasureTheory Set

namespace QuantumMonotoneMetrics

/-- A nonnegative resolvent deficit with zero logarithmic-mean integral vanishes
almost everywhere on the positive half-line. -/
theorem ae_resolventDefect_eq_zero {D : ℝ → ℝ}
    (hD : ∀ s > 0, 0 ≤ D s) (hi : IntegrableOn (fun s ↦ D s / (1 + s)) (Ioi 0))
    (hzero : (∫ s in Ioi 0, D s / (1 + s)) = 0) :
    D =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hp : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < s :=
    ae_restrict_mem measurableSet_Ioi
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s ↦ D s / (1 + s)) := by
    filter_upwards [hp] with s hs
    exact div_nonneg (hD s hs) (by positivity)
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hzero
  filter_upwards [hp, hz] with s hs hvalue
  change D s / (1 + s) = 0 at hvalue
  have hdenom : (1 + s : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have h := (div_eq_iff hdenom).mp hvalue
  change D s = 0
  simpa only [zero_mul] using h

/-- Once the logarithmic-mean integral vanishes, integrating the same deficit
against any other density yields zero. -/
theorem setIntegral_mul_resolventDefect_eq_zero {D : ℝ → ℝ}
    (hD : ∀ s > 0, 0 ≤ D s) (hi : IntegrableOn (fun s ↦ D s / (1 + s)) (Ioi 0))
    (hzero : (∫ s in Ioi 0, D s / (1 + s)) = 0) (w : ℝ → ℝ) :
    (∫ s in Ioi 0, w s * D s) = 0 := by
  calc
    _ = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_resolventDefect_eq_zero hD hi hzero] with s hs
      change D s = 0 at hs
      simp only [hs, mul_zero]
    _ = 0 := integral_zero ℝ ℝ

end QuantumMonotoneMetrics
