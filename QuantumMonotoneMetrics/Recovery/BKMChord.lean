/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.BKMLogIncrements
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From a fixed pair's log identity to a zero BKM deficit on its affine chord -/

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

noncomputable section

namespace BKMFisherFamily

open QuantumMonotoneMetrics PetzMetricConverse PetzKuboMori
open PetzChannelMultiplicationOrder MatrixLogLoewner

private theorem deriv_zero_at_left
    (f d : ℝ → ℝ) (hd : ∀ t ∈ Icc 0 1, HasDerivWithinAt f (d t) (Icc 0 1) t)
    (hn : ∀ t ∈ Icc 0 1, 0 ≤ d t) (he : f 1 = f 0) : d 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hfull (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : HasDerivAt f (d t) t :=
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hfull t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hfull t ht).deriv.symm ▸ hn t (interior_subset ht))
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) : f t = f 0 :=
    le_antisymm ((hm ht h1 ht.2).trans_eq he) (hm h0 ht ht.1)
  have hconst : HasDerivWithinAt f 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (f 0)).congr_of_mem hc h0
  exact ((hd 0 h0).derivWithin (uniqueDiffOn_Icc_zero_one 0 h0)).symm.trans
    (hconst.derivWithin (uniqueDiffOn_Icc_zero_one 0 h0))

private def realTraceAgainst {ι : Type} [Fintype ι] [DecidableEq ι] (X : Mat ι) : Mat ι →L[ℝ] ℝ :=
  (Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap).comp
    (ContinuousLinearMap.mul ℝ (Mat ι) X)

private theorem realTraceAgainst_inverseResponse
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : FaithfulDensity ι) (X : Tangent ι) :
    realTraceAgainst X.val.val (inverseResponse ρ.val X.val.val) = metricForm kuboMori ρ X X := by
  let S := inverseResponse ρ.val X.val.val
  change (X.val.val * S).trace.re = (star (vectorize X.val.val) ⬝ᵥ vectorize S).re
  have h (A B : Mat ι) : star (vectorize A) ⬝ᵥ vectorize B = (Aᴴ * B).trace := by
    rw [star_vec_dotProduct_vec, ← trace_transpose, transpose_mul, transpose_transpose,
      conjTranspose_transpose, trace_mul_comm]
    rfl
  rw [h, show X.val.valᴴ = X.val.val from X.val.property]

/-- If a faithful pair satisfies the channel log-increment identity, its difference
has zero BKM loss at the first state, with no tangency assumption on the original curve. -/
theorem metric_eq_of_log_sub_eq_dual
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ σ : FaithfulDensity ι)
    (hτ : (Φ.map ρ.val).PosDef) (hυ : (Φ.map σ.val).PosDef)
    (X : Tangent ι) (hX : X.val.val = σ.val - ρ.val)
    (hlog : cfc Real.log σ.val - cfc Real.log ρ.val =
      Φ.map.dual (cfc Real.log (Φ.map σ.val) - cfc Real.log (Φ.map ρ.val))) :
    metricForm kuboMori ρ X X =
      metricForm kuboMori (mapFaithful Φ ρ hτ) (mapTangent Φ X) (mapTangent Φ X) := by
  let A : ℝ → Mat ι := fun t ↦ ρ.val + t • X.val.val
  let B : ℝ → Mat κ := fun t ↦ Φ.map (A t)
  let Y := mapTangent Φ X
  let L := (Φ.map.restrictScalars ℝ).toContinuousLinearMap
  have hAff (t : ℝ) : A t = (1 - t) • ρ.val + t • σ.val := by
    dsimp [A]
    rw [hX]
    module
  have hA (t : ℝ) (ht : t ∈ Icc 0 1) : (A t).PosDef := by
    rw [hAff]
    exact Matrix.PosDef.Convex ρ.property.1 σ.property.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hB (t : ℝ) (ht : t ∈ Icc 0 1) : (B t).PosDef := by
    change (L (A t)).PosDef
    rw [hAff, map_add, map_smul, map_smul]
    exact Matrix.PosDef.Convex hτ hυ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ρt (t : ℝ) (ht : t ∈ Icc 0 1) : FaithfulDensity ι :=
    ⟨A t, hA t ht, by
      simp [A, Matrix.trace_add, Matrix.trace_smul, tangent_trace_eq_zero, ρ.property.2]⟩
  let F := fun t ↦ realTraceAgainst X.val.val (cfc Real.log (A t)) -
    realTraceAgainst Y.val.val (cfc Real.log (B t))
  let d := fun t ↦ realTraceAgainst X.val.val (inverseResponse (A t) X.val.val) -
    realTraceAgainst Y.val.val (inverseResponse (B t) Y.val.val)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt F (d t) (Icc 0 1) t := by
    have ha : HasDerivAt A X.val.val t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const X.val.val).const_add ρ.val
    have hb : HasDerivAt B Y.val.val t := L.hasFDerivAt.comp_hasDerivAt t ha
    have hla := (hasFDerivWithinAt_log (hA t ht)).comp_hasDerivWithinAt t ha.hasDerivWithinAt
      (fun s hs ↦ hA s hs)
    have hlb := (hasFDerivWithinAt_log (hB t ht)).comp_hasDerivWithinAt t hb.hasDerivWithinAt
      (fun s hs ↦ hB s hs)
    have hx := hla.congr_deriv (logDerivative_eq_inverseResponse (ρt t ht) X)
    have hy := hlb.congr_deriv (logDerivative_eq_inverseResponse
      (mapFaithful Φ (ρt t ht) (hB t ht)) Y)
    exact ((realTraceAgainst X.val.val).hasFDerivAt.comp_hasDerivWithinAt t hx).sub
      ((realTraceAgainst Y.val.val).hasFDerivAt.comp_hasDerivWithinAt t hy)
  have hdmetric (t : ℝ) (ht : t ∈ Icc 0 1) :
      d t = metricForm kuboMori (ρt t ht) X X -
        metricForm kuboMori (mapFaithful Φ (ρt t ht) (hB t ht)) Y Y := by
    exact congrArg₂ (· - ·) (realTraceAgainst_inverseResponse (ρt t ht) X)
      (realTraceAgainst_inverseResponse (mapFaithful Φ (ρt t ht) (hB t ht)) Y)
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ d t := by
    rw [hdmetric t ht, sub_nonneg]
    exact metricForm_monotone kuboMori_operatorMonotone (fun _ ↦ kuboMori_pos)
      (fun _ ↦ kuboMori_symmetric) Φ (ρt t ht) X (hB t ht)
  have hends : realTraceAgainst X.val.val (cfc Real.log σ.val - cfc Real.log ρ.val) =
      realTraceAgainst Y.val.val (cfc Real.log (Φ.map σ.val) - cfc Real.log (Φ.map ρ.val)) := by
    rw [hlog]
    exact congrArg Complex.re (MatrixMap.Dual.trace_eq Φ.map X.val.val _).symm
  rw [map_sub, map_sub] at hends
  have hA0 : A 0 = ρ.val := by simp [A]
  have hA1 : A 1 = σ.val := by simp [hAff]
  have he : F 1 = F 0 := by
    simp only [F, B, hA0, hA1]
    linarith only [hends]
  have hz := deriv_zero_at_left F d hd hn he
  have hz0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [hdmetric 0 hz0, sub_eq_zero] at hz
  have hr : ρt 0 hz0 = ρ := Subtype.ext hA0
  simpa only [hr] using hz

end BKMFisherFamily
