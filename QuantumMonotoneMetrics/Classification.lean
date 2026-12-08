/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.ConverseClassification
import QuantumMonotoneMetrics.OperatorNecessity

/-!
# The finite quantum Petz correspondence

A binary-normalized, rectangular-CPTP-monotone metric on the faithful states
determines a unique positive normalized symmetric operator-monotone response.
Conversely, each response defines such a metric. Responses in this equivalence
are functions on the positive reals.
-/

noncomputable section

namespace PetzClassification

open QuantumMonotoneMetrics PetzPerspective PetzResponseOrder PetzMetricConverse
open PetzFullMetricFormula PetzHomogeneousPairKernel

/-- Faithful-state monotone metrics with squared length four at the binary Fisher anchor. -/
def NormalizedMetric :=
  {G : MonotoneMetricFamily // G.g binaryUniform binaryDifference binaryDifference = 4}

/-- A function on positive ratios, extended by zero for finite matrix functional calculus. -/
def extendResponse (f : {t : ℝ // 0 < t} → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 < t then f ⟨t, ht⟩ else 0

/-- Functional calculus at a positive argument reads the original response value. -/
theorem extendResponse_of_pos (f : {t : ℝ // 0 < t} → ℝ) (t : ℝ) (ht : 0 < t) :
    extendResponse f t = f ⟨t, ht⟩ := dite_eq_left ht

/-- Positive, normalized symmetric responses that are operator-monotone in every finite size. -/
structure NormalizedResponse where
  /-- The response at a strictly positive ratio. -/
  toFun : {t : ℝ // 0 < t} → ℝ
  /-- Strict positivity on the positive half-line. -/
  positive : ∀ t, 0 < toFun t
  /-- The reciprocal relation for the two arguments of the metric kernel. -/
  symmetric : ∀ t, toFun t = t.val * toFun ⟨1 / t.val, one_div_pos.mpr t.property⟩
  /-- The value at one fixes the metric's Fisher scale. -/
  one : toFun ⟨1, zero_lt_one⟩ = 1
  /-- Monotonicity on positive-definite matrices in the Löwner order. -/
  operatorMonotone : PosOperatorMonotone (extendResponse toFun)

/-- A response is determined by its values at positive ratios. -/
theorem NormalizedResponse.ext {f g : NormalizedResponse} (h : f.toFun = g.toFun) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem extendResponse_positive (f : NormalizedResponse) (t : ℝ) (ht : 0 < t) :
    0 < extendResponse f.toFun t := by
  rw [extendResponse_of_pos _ _ ht]
  exact f.positive ⟨t, ht⟩

private theorem extendResponse_symmetric (f : NormalizedResponse) (t : ℝ) (ht : 0 < t) :
    extendResponse f.toFun t = t * extendResponse f.toFun (1 / t) := by
  rw [extendResponse_of_pos _ _ ht, extendResponse_of_pos _ _ (one_div_pos.mpr ht)]
  exact f.symmetric ⟨t, ht⟩

private theorem extendResponse_one (f : NormalizedResponse) : extendResponse f.toFun 1 = 1 := by
  rw [extendResponse_of_pos _ _ zero_lt_one]
  exact f.one

private theorem metricFamily_ext {G H : MonotoneMetricFamily}
    (h : ∀ {α : Type} [Fintype α] (ρ : FaithfulDensity α) (A B : Tangent α),
      G.g ρ A B = H.g ρ A B) : G = H := by
  have hg : @G.g = @H.g := by
    funext α _ ρ
    exact LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ h ρ A B
  cases G
  cases H
  cases hg
  rfl

/-- Two normalized metric families with the same response at all positive ratios agree. -/
theorem normalizedMetric_eq_of_pairResponse {G H : NormalizedMetric}
    (h : ∀ t ht, pairResponse G.val t ht = pairResponse H.val t ht) : G = H := by
  apply Subtype.ext
  apply metricFamily_ext
  intro α _ ρ A B
  classical
  rw [metric_eq_sum_pairResponse G.val G.property, metric_eq_sum_pairResponse H.val H.property]
  simp only [h]

/-- The normalized metric whose matrix coefficients are specified by the response. -/
def metricOfResponse (f : NormalizedResponse) : NormalizedMetric :=
  ⟨metricFamily (extendResponse f.toFun) f.operatorMonotone (extendResponse_positive f)
      (extendResponse_symmetric f),
    metricFamily_normalized (extendResponse f.toFun) f.operatorMonotone (extendResponse_positive f)
      (extendResponse_symmetric f) (extendResponse_one f)⟩

/-- The metric constructed from a response recovers its value at every positive ratio. -/
theorem metricOfResponse_pairResponse (f : NormalizedResponse) (t : ℝ) (ht : 0 < t) :
    pairResponse (metricOfResponse f).val t ht = f.toFun ⟨t, ht⟩ :=
  (metricFamily_pairResponse (extendResponse f.toFun) f.operatorMonotone
    (extendResponse_positive f) (extendResponse_symmetric f) (extendResponse_one f) ht).trans
      (extendResponse_of_pos _ _ ht)

/-- The response determined by the binary off-diagonal lengths of a normalized metric. -/
def responseOfMetric (G : NormalizedMetric) : NormalizedResponse where
  toFun t := pairResponse G.val t.val t.property
  positive t := pairResponse_pos G.val t.val t.property
  symmetric t := pairResponse_reciprocal G.val t.val t.property
  one := pairResponse_one G.val
  operatorMonotone := response_operatorMonotone G.val G.property

/-- The equivalence between normalized finite quantum monotone metrics and their Petz responses. -/
def normalizedMetricEquivResponse : NormalizedMetric ≃ NormalizedResponse where
  toFun := responseOfMetric
  invFun := metricOfResponse
  left_inv G := normalizedMetric_eq_of_pairResponse (metricOfResponse_pairResponse
    (responseOfMetric G))
  right_inv f := NormalizedResponse.ext (funext fun t ↦ metricOfResponse_pairResponse f t.val t.property)

/-- The positive multiple of the Fisher metric fixed by the binary anchor. -/
def fisherScale (G : MonotoneMetricFamily) : ℝ :=
  (diagonalRestriction G).uniformScalar 2 (by decide)

/-- Positive definiteness at the binary anchor makes the scale strictly positive. -/
theorem fisherScale_pos (G : MonotoneMetricFamily) : 0 < fisherScale G := uniformScalar_pos G

private def scaleMetric (G : MonotoneMetricFamily) {s : ℝ} (hs : 0 < s) : MonotoneMetricFamily where
  g ρ := s • G.g ρ
  symm ρ A B := by
    change s * G.g ρ A B = s * G.g ρ B A
    rw [G.symm ρ A B]
  pos ρ A hA := mul_pos hs (G.pos ρ A hA)
  monotone Φ ρ A h := mul_le_mul_of_nonneg_left (G.monotone Φ ρ A h) hs.le

private theorem pairKernel_scaleMetric (G : MonotoneMetricFamily) {s : ℝ} (hs : 0 < s)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairKernel (scaleMetric G hs) x y hx hy = s * pairKernel G x y hx hy := by
  unfold pairKernel PetzFlagPairSplitting.pairCoefficient
  exact mul_div_assoc _ _ _

/-- Divide a monotone metric by its Fisher scale to obtain a normalized metric. -/
def normalizeMetric (G : MonotoneMetricFamily) : NormalizedMetric := by
  refine ⟨scaleMetric G (inv_pos.mpr (fisherScale_pos G)), ?_⟩
  change (fisherScale G)⁻¹ * G.g binaryUniform binaryDifference binaryDifference = 4
  have hAnchor : G.g binaryUniform binaryDifference binaryDifference = fisherScale G * 4 := by
    rw [fisherScale, uniformScalar_eq_binary]
    ring
  calc
    _ = (fisherScale G)⁻¹ * (fisherScale G * 4) := congrArg ((fisherScale G)⁻¹ * ·) hAnchor
    _ = 4 := by rw [← mul_assoc, inv_mul_cancel₀ (fisherScale_pos G).ne', one_mul]

/-- The Fisher scale recovers all bilinear values of the original metric. -/
theorem g_eq_fisherScale_mul_normalizeMetric {α : Type} [Fintype α] (G : MonotoneMetricFamily)
    (ρ : FaithfulDensity α) (A B : Tangent α) :
    G.g ρ A B = fisherScale G * (normalizeMetric G).val.g ρ A B := by
  change G.g ρ A B = fisherScale G * ((fisherScale G)⁻¹ * G.g ρ A B)
  rw [← mul_assoc, mul_inv_cancel₀ (fisherScale_pos G).ne', one_mul]

/-- Overall metric scale cancels in the recovered positive response. -/
theorem pairResponse_normalizeMetric (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) :
    pairResponse (normalizeMetric G).val t ht = pairResponse G t ht := by
  change pairResponse (scaleMetric G (inv_pos.mpr (fisherScale_pos G))) t ht = _
  simp only [pairResponse, pairKernel_scaleMetric]
  exact mul_div_mul_left _ _ (inv_pos.mpr (fisherScale_pos G)).ne'

/-- Every monotone metric has an operator-monotone response, at any positive Fisher scale. -/
theorem response_operatorMonotone_all (G : MonotoneMetricFamily) : PosOperatorMonotone (response G) := by
  have h : response (normalizeMetric G).val = response G := by
    funext t
    by_cases ht : 0 < t
    · simpa only [response_of_pos _ t ht] using pairResponse_normalizeMetric G t ht
    · simp [response, ht]
  rw [← h]
  intro α _ _ A B hA hB hAB
  exact response_operatorMonotone (normalizeMetric G).val (normalizeMetric G).property hA hB hAB

end PetzClassification
