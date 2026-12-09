/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar resolvent integrals on the positive half-line -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace QuantumMonotoneMetrics

/-- The scalar logarithmic divided difference is the integral of a product of resolvents.
At the diagonal the integral is one. -/
theorem bkm_resolvent_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦ ((1 + s) * (x + s))⁻¹) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, ((1 + s) * (x + s))⁻¹) =
        if x = 1 then 1 else Real.log x / (x - 1) := by
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ ((1 + s) * (x + s))⁻¹ := by
    intro s hs
    have hs' : 0 < s := hs
    positivity
  by_cases h : x = 1
  · subst x
    let F (s : ℝ) : ℝ := -(s + 1)⁻¹
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (((1 + s) * (1 + s))⁻¹) s := by
      intro s hs
      have hs' : 0 ≤ s := hs
      have h₁ : s + 1 ≠ 0 := by positivity
      convert (((hasDerivAt_id s).add_const (1 : ℝ)).inv h₁).neg using 1
      · funext t
        simp [F]
      · simp [neg_div, one_div, pow_two, add_comm]
    have hinv : Tendsto (fun s : ℝ ↦ (s + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have hF : Tendsto F atTop (𝓝 0) := by
      simpa [F] using hinv.neg
    have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos hF
    refine ⟨hi, ?_⟩
    simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hF
  · have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr h
    let F (s : ℝ) : ℝ := (Real.log (s + 1) - Real.log (s + x)) / (x - 1)
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (((1 + s) * (x + s))⁻¹) s := by
      intro s hs
      have hs' : 0 ≤ s := hs
      have h₁ : s + 1 ≠ 0 := by positivity
      have hx' : s + x ≠ 0 := by positivity
      have deriv := ((((hasDerivAt_id s).add_const 1).log h₁).sub
        (((hasDerivAt_id s).add_const x).log hx')).div_const (x - 1)
      convert deriv using 1
      · funext t
        simp [F]
      · simp only [id_eq]
        have h₁' : 1 + s ≠ 0 := by positivity
        have hx'' : x + s ≠ 0 := by positivity
        field_simp [h₁, hx', h₁', hx'', hsub]
        ring
    have hinv : Tendsto (fun s : ℝ ↦ (s + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ x tendsto_id)
    have hratio : Tendsto (fun s : ℝ ↦ 1 + (1 - x) * (s + x)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (1 - x))
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + (1 - x) * (s + x)⁻¹)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hdiff : Tendsto (fun s : ℝ ↦ Real.log (s + 1) - Real.log (s + x)) atTop (𝓝 0) := by
      apply hlog.congr'
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
      have hs' : 0 < s := hs
      have h₁ : s + 1 ≠ 0 := by positivity
      have hx' : s + x ≠ 0 := by positivity
      rw [← Real.log_div h₁ hx']
      congr 1
      field_simp [hx']
      ring
    have hF : Tendsto F atTop (𝓝 0) := by simpa [F] using hdiff.div_const (x - 1)
    have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos hF
    refine ⟨hi, ?_⟩
    simpa [F, h, neg_div] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hF

/-- The inverse square root is the integral of the resolvent with density
`1 / (π * √s)` on the positive half-line. -/
theorem geometric_resolvent_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦ (Real.pi * Real.sqrt s * (x + s))⁻¹) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, (Real.pi * Real.sqrt s * (x + s))⁻¹) = (Real.sqrt x)⁻¹ := by
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hxp := Real.sq_sqrt hx.le
  let c : ℝ := 2 / (Real.pi * Real.sqrt x)
  let F (s : ℝ) : ℝ := c * Real.arctan (Real.sqrt s / Real.sqrt x)
  have hcont : Continuous F :=
    continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))
  have hd : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt F ((Real.pi * Real.sqrt s * (x + s))⁻¹) s := by
    intro s hs
    have hs' : 0 < s := hs
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs'
    have hsum : x + s ≠ 0 := by positivity
    have ht : 1 + (Real.sqrt s / Real.sqrt x) ^ 2 = (x + s) / x := by
      rw [div_pow, hxp, Real.sq_sqrt hs'.le]
      field_simp [hx.ne']
    have deriv := (((Real.hasDerivAt_sqrt hs'.ne').div_const (Real.sqrt x)).arctan).const_mul c
    convert deriv using 1
    rw [ht]
    dsimp [c]
    field_simp [Real.pi_pos.ne', hxs.ne', hss.ne', hx.ne', hsum]
    ring_nf
    rw [hxp]
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (Real.pi * Real.sqrt s * (x + s))⁻¹ := by
    intro s hs
    have hs' : 0 < s := hs
    positivity
  have hscale : Tendsto (fun s : ℝ ↦ Real.sqrt s / Real.sqrt x) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      Real.tendsto_sqrt_atTop.atTop_mul_const (inv_pos.mpr hxs)
  have hlimit : Tendsto F atTop (𝓝 (c * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hscale).const_mul c
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hd hpos hlimit
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd hi hlimit]
  simp only [F, Real.sqrt_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  dsimp [c]
  field_simp [Real.pi_pos.ne', hxs.ne']

end QuantumMonotoneMetrics
