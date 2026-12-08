/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Classification
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # Three normalized faithful-state metrics from their operator-monotone responses -/

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace PetzStandardMetrics

open PetzClassification PetzPerspective QuantumMonotoneMetrics PetzHomogeneousPairKernel

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem pos_of_mem_spectrum {A : Mat α} (hA : A.PosDef) {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    0 < t := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact hA.eigenvalues_pos i

private theorem cfc_extend_eq (f : {t : ℝ // 0 < t} → ℝ) (g : ℝ → ℝ)
    (h : ∀ t ht, f ⟨t, ht⟩ = g t) {A : Mat α} (hA : A.PosDef) :
    cfc (extendResponse f) A = cfc g A := by
  apply cfc_congr
  intro t ht
  rw [extendResponse_of_pos _ _ (pos_of_mem_spectrum hA ht)]
  exact h _ _

private theorem cfc_one_add {A : Mat α} (hA : A.PosDef) :
    cfc (fun t : ℝ ↦ 1 + t) A = 1 + A := by
  rw [cfc_const_add (1 : ℝ) (fun t : ℝ ↦ t) A continuous_id.continuousOn hA.isHermitian.isSelfAdjoint,
    cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, map_one]

private theorem arithmetic_cfc {A : Mat α} (hA : A.PosDef) :
    cfc (extendResponse (fun t ↦ (1 + t.val) / 2)) A = (1 / 2 : ℝ) • (1 + A) := by
  rw [cfc_extend_eq _ (fun t ↦ (1 / 2 : ℝ) * (1 + t)) (fun _ _ ↦ by ring) hA,
    cfc_const_mul, cfc_one_add hA]

/-- The arithmetic response gives the symmetric logarithmic derivative metric, with the
binary Fisher normalization (four times the usual Bures metric). -/
def buresResponse : NormalizedResponse where
  toFun t := (1 + t.val) / 2
  positive t := by have := t.property; positivity
  symmetric t := by field_simp [t.property.ne']; ring
  one := by norm_num
  operatorMonotone := by
    intro ι _ _ A B hA hB hAB
    rw [arithmetic_cfc hA, arithmetic_cfc hB]
    exact smul_le_smul_of_nonneg_left (add_le_add (le_refl 1) hAB) (by norm_num)

private theorem harmonic_cfc {A : Mat α} (hA : A.PosDef) :
    cfc (extendResponse (fun t ↦ 2 * t.val / (1 + t.val))) A =
      (2 : ℝ) • (1 - Ring.inverse (1 + A)) := by
  have hne (t : ℝ) (ht : t ∈ spectrum ℝ A) : 1 + t ≠ 0 :=
    (add_pos zero_lt_one (pos_of_mem_spectrum hA ht)).ne'
  rw [cfc_extend_eq _ (fun t : ℝ ↦ 2 * (1 - (1 + t)⁻¹))
    (fun t ht ↦ by field_simp [(add_pos zero_lt_one ht).ne']; ring) hA,
    cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    cfc_sub (fun _ : ℝ ↦ 1) (fun t ↦ (1 + t)⁻¹) A continuousOn_const
      (A.finite_real_spectrum.continuousOn _), cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint,
    cfc_inv (fun t : ℝ ↦ 1 + t) A hne (A.finite_real_spectrum.continuousOn _)
      hA.isHermitian.isSelfAdjoint, cfc_one_add hA]

/-- The harmonic response gives the maximal metric among Fisher-normalized monotone metrics
by the extremal bounds of Petz and Sudár,
[*Geometries of quantum states* (1996)](https://doi.org/10.1063/1.531535), §IV.
Maximality is a literature result outside this formalization. -/
def harmonicResponse : NormalizedResponse where
  toFun t := 2 * t.val / (1 + t.val)
  positive t := by have := t.property; positivity
  symmetric t := by
    have ht := t.property
    field_simp
    ring
  one := by norm_num
  operatorMonotone := by
    intro ι _ _ A B hA hB hAB
    rw [harmonic_cfc hA, harmonic_cfc hB]
    have hstrict : IsStrictlyPositive (1 + A) := (Matrix.PosDef.one.add hA).isStrictlyPositive
    exact smul_le_smul_of_nonneg_left
      (sub_le_sub_left (CStarAlgebra.ringInverse_le_ringInverse (add_le_add (le_refl 1) hAB) hstrict) 1)
      (by norm_num)

private theorem cfc_real_sqrt {A : Mat α} (hA : A.PosDef) :
    cfc Real.sqrt A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt _ hA.posSemidef.nonneg, cfcₙ_eq_cfc]

private theorem wignerYanase_cfc {A : Mat α} (hA : A.PosDef) :
    cfc (extendResponse (fun t ↦ (1 + Real.sqrt t.val)^2 / 4)) A =
      (1 / 4 : ℝ) • ((1 + A) + (2 : ℝ) • CFC.sqrt A) := by
  rw [cfc_extend_eq _ (fun t ↦ (1 / 4 : ℝ) * ((1 + t) + 2 * Real.sqrt t))
    (fun t ht ↦ by nlinarith [Real.sq_sqrt ht.le]) hA, cfc_const_mul,
    cfc_add A (fun t ↦ 1 + t) (fun t ↦ 2 * Real.sqrt t), cfc_one_add hA,
    cfc_const_mul, cfc_real_sqrt hA]

/-- The Wigner–Yanase response is a positive combination of the arithmetic response
and the operator square root. -/
def wignerYanaseResponse : NormalizedResponse where
  toFun t := (1 + Real.sqrt t.val)^2 / 4
  positive t := by positivity
  symmetric t := by
    change (1 + Real.sqrt t.val)^2 / 4 = t.val * ((1 + Real.sqrt (1 / t.val))^2 / 4)
    rw [one_div, Real.sqrt_inv]
    calc
      _ = (Real.sqrt t.val)^2 * ((1 + (Real.sqrt t.val)⁻¹)^2 / 4) := by
        field_simp [(Real.sqrt_pos.mpr t.property).ne']
        ring
      _ = _ := by rw [Real.sq_sqrt t.property.le]
  one := by norm_num
  operatorMonotone := by
    intro ι _ _ A B hA hB hAB
    rw [wignerYanase_cfc hA, wignerYanase_cfc hB]
    exact smul_le_smul_of_nonneg_left (add_le_add (add_le_add (le_refl 1) hAB)
      (smul_le_smul_of_nonneg_left (CFC.sqrt_le_sqrt _ _ hAB) (by norm_num))) (by norm_num)

/-- The binary-normalized Bures (SLD Fisher) metric. -/
def buresMetric : NormalizedMetric := metricOfResponse buresResponse

/-- The binary-normalized harmonic metric. -/
def harmonicMetric : NormalizedMetric := metricOfResponse harmonicResponse

/-- The binary-normalized Wigner–Yanase metric. -/
def wignerYanaseMetric : NormalizedMetric := metricOfResponse wignerYanaseResponse

/-- Recover the arithmetic response from the Bures metric. -/
theorem buresMetric_pairResponse (t : ℝ) (ht : 0 < t) :
    pairResponse buresMetric.val t ht = (1 + t) / 2 :=
  metricOfResponse_pairResponse buresResponse t ht

/-- Recover the harmonic response from the harmonic metric. -/
theorem harmonicMetric_pairResponse (t : ℝ) (ht : 0 < t) :
    pairResponse harmonicMetric.val t ht = 2 * t / (1 + t) :=
  metricOfResponse_pairResponse harmonicResponse t ht

/-- Recover the Wigner–Yanase response from its metric. -/
theorem wignerYanaseMetric_pairResponse (t : ℝ) (ht : 0 < t) :
    pairResponse wignerYanaseMetric.val t ht = (1 + Real.sqrt t)^2 / 4 :=
  metricOfResponse_pairResponse wignerYanaseResponse t ht

/-- All three explicit metrics contract under every rectangular CPTP channel at a faithful
output, for arbitrary traceless Hermitian tangents. -/
theorem standardMetrics_contract {β : Type} [Fintype β] (Φ : CPTPMap α β ℂ)
    (ρ : FaithfulDensity α) (X : Tangent α) (h : (Φ.map ρ.val).PosDef) :
    let contracts (G : NormalizedMetric) :=
      G.val.g (mapFaithful Φ ρ h) (mapTangent Φ X) (mapTangent Φ X) ≤ G.val.g ρ X X
    contracts buresMetric ∧ contracts harmonicMetric ∧ contracts wignerYanaseMetric :=
  ⟨buresMetric.val.monotone Φ ρ X h, harmonicMetric.val.monotone Φ ρ X h,
    wignerYanaseMetric.val.monotone Φ ρ X h⟩

/-- The three recovered responses take distinct exact values at eigenvalue ratio four. -/
theorem responses_at_four :
    pairResponse buresMetric.val 4 (by norm_num) = 5 / 2 ∧
    pairResponse harmonicMetric.val 4 (by norm_num) = 8 / 5 ∧
    pairResponse wignerYanaseMetric.val 4 (by norm_num) = 9 / 4 := by
  rw [buresMetric_pairResponse, harmonicMetric_pairResponse, wignerYanaseMetric_pairResponse]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [hs]

end PetzStandardMetrics
