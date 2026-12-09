import QuantumMonotoneMetrics
import QuantumMonotoneMetrics.Examples
import QuantumMonotoneMetrics.FlagIsometry
import QuantumMonotoneMetrics.Recovery

/-! # An external consumer of the classification, examples and recovery theorems -/

open scoped MatrixOrder ComplexOrder
open QuantumMonotoneMetrics PetzClassification PetzFullMetricFormula
open PetzHomogeneousPairKernel PetzUnitaryCovariance PetzStandardMetrics
open PetzFlagPairSplitting (binarySimplex)
open CencovPetz (MarkovMorphism)

example {α : Type} [Fintype α] (G : NormalizedMetric) (ρ : FaithfulDensity α)
    (A B : Tangent α) :
    (normalizedMetricEquivResponse.symm (normalizedMetricEquivResponse G)).val.g ρ A B =
      G.val.g ρ A B :=
  congrArg (fun H : NormalizedMetric ↦ H.val.g ρ A B)
    (normalizedMetricEquivResponse.symm_apply_apply G)

example (f : NormalizedResponse) (t : {x : ℝ // 0 < x}) :
    (normalizedMetricEquivResponse (normalizedMetricEquivResponse.symm f)).toFun t = f.toFun t :=
  congrArg (fun h : NormalizedResponse ↦ h.toFun t)
    (normalizedMetricEquivResponse.apply_symm_apply f)

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (f : NormalizedResponse)
    (Φ : CPTPMap α β ℂ) (ρ : FaithfulDensity α) (A : Tangent α) (h : (Φ.map ρ.val).PosDef) :
    let G := (normalizedMetricEquivResponse.symm f).val
    G.g (mapFaithful Φ ρ h) (mapTangent Φ A) (mapTangent Φ A) ≤ G.g ρ A A :=
  (normalizedMetricEquivResponse.symm f).val.monotone Φ ρ A h

example {α : Type} [Fintype α] [DecidableEq α] (G : NormalizedMetric) {A B : Mat α}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    let f := extendResponse (normalizedMetricEquivResponse G).toFun
    cfc f A ≤ cfc f B :=
  (normalizedMetricEquivResponse G).operatorMonotone hA hB hAB

example : ¬ Commute exampleQubit.val pauliXTangent.val.val :=
  exampleQubit_not_commute_pauliX

example : buresMetric.val.g exampleQubit pauliXTangent pauliXTangent = 4 ∧
    harmonicMetric.val.g exampleQubit pauliXTangent pauliXTangent = 16 / 3 :=
  exampleQubit_pauliX_lengths

private noncomputable def transition : Fin 2 → Fin 3 → ℝ :=
  ![![1 / 2, 1 / 3, 1 / 6], ![1 / 4, 0, 3 / 4]]

private noncomputable def kernel : MarkovMorphism (Fin 2) (Fin 3) where
  K := transition
  nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [transition]
  row_sum_eq_one := by
    intro i
    fin_cases i <;> norm_num [transition, Fin.sum_univ_three]
  col_pos := by
    intro j
    use 0
    fin_cases j <;> norm_num [transition]

private noncomputable def channel : CPTPMap (Fin 2) (Fin 3) ℂ := kernel.toCPTPMap

private theorem output_posDef : (channel.map exampleQubit.val).PosDef :=
  kernel.toCPTPMap_posDef exampleQubit.property.1

example :
    harmonicMetric.val.g (mapFaithful channel exampleQubit output_posDef)
        (mapTangent channel binaryDifference) (mapTangent channel binaryDifference) ≤
      harmonicMetric.val.g exampleQubit binaryDifference binaryDifference :=
  harmonicMetric.val.monotone channel exampleQubit binaryDifference output_posDef

private noncomputable def mixedTangent : Tangent (Fin 2) :=
  binaryDifference + pairTangent (i := (0 : Fin 2)) (j := 1) (by decide) (1 + Complex.I)

private theorem mixedTangent_matrix :
    mixedTangent.val.val = ![![(1 : ℂ), 1 + Complex.I], ![1 - Complex.I, -1]] := by
  change binaryDifference.val.val + (pairTangent (i := (0 : Fin 2)) (j := 1) (by decide)
    (1 + Complex.I)).val.val = _
  rw [binaryDifference_matrix, pairTangent_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply, Matrix.single_apply, Complex.star_def, sub_eq_add_neg]

open FaithfulRecovery PetzMetricConverse in
example :
    let Y := mapTangent channel mixedTangent
    let E := mixedTangent - mapTangent
      (recoveryChannel channel exampleQubit.property.1 output_posDef) Y
    E.val.val.traceNorm ^ 2 ≤ metricForm Real.sqrt exampleQubit E E ∧
      metricForm Real.sqrt exampleQubit E E ≤
        metricForm Real.sqrt exampleQubit mixedTangent mixedTangent -
          metricForm Real.sqrt (mapFaithful channel exampleQubit output_posDef) Y Y :=
  tangent_recovery_defect channel exampleQubit output_posDef mixedTangent

example (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4) :
    G.g (diagonalFaithful (binarySimplex (2 / 3) (by norm_num) (by norm_num)))
      mixedTangent mixedTangent = 9 / 2 + 12 / pairResponse G 2 (by norm_num) := by
  let p := binarySimplex (2 / 3) (by norm_num) (by norm_num)
  let f := metricEntryContribution G p mixedTangent mixedTangent
  have h₀ : p.p 0 = 2 / 3 := rfl
  have h₁ : p.p 1 = 1 / 3 := by
    change 1 - (2 / 3 : ℝ) = 1 / 3
    norm_num
  have h₀₀ : f 0 0 = 3 / 2 := by
    unfold f metricEntryContribution
    rw [mixedTangent_matrix, pairResponse_congr G _ zero_lt_one (div_self (p.p_ne_zero 0)),
      pairResponse_one, h₀]
    norm_num
  have h₁₁ : f 1 1 = 3 := by
    unfold f metricEntryContribution
    rw [mixedTangent_matrix, pairResponse_congr G _ zero_lt_one (div_self (p.p_ne_zero 1)),
      pairResponse_one, h₁]
    norm_num [Complex.mul_re]
  have h₀₁ : f 0 1 = 6 / pairResponse G 2 (by norm_num) := by
    have hratio : p.p 0 / p.p 1 = 2 := by rw [h₀, h₁]; norm_num
    unfold f metricEntryContribution
    rw [mixedTangent_matrix, pairResponse_congr G _ (by norm_num) hratio, h₁]
    change (star (1 + Complex.I) * (1 + Complex.I)).re /
      ((1 / 3) * pairResponse G 2 (by norm_num)) = _
    have hnum : (star (1 + Complex.I) * (1 + Complex.I)).re = 2 := by
      norm_num [Complex.mul_re]
    rw [hnum, div_mul_eq_div_div]
    norm_num
  have h₁₀ : f 1 0 = 6 / pairResponse G 2 (by norm_num) :=
    (metricEntryContribution_swap G p mixedTangent mixedTangent 1 0).trans h₀₁
  change G.g (diagonalFaithful p) mixedTangent mixedTangent = _
  rw [metric_diagonal_eq_sum_pairResponse G hNorm]
  change (∑ i, ∑ j, f i j) = _
  simp only [Fin.sum_univ_two, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

section BKMRecovery

open Set FaithfulRecovery PetzFlagIsometry PetzKuboMori
open scoped Matrix.Norms.L2Operator

private noncomputable def attach : CPTPMap (Fin 2) (Fin 2 × Fin 2) ℂ :=
  prepare binaryUniform

example (ρ : ℝ → FaithfulDensity (Fin 2)) (X : ℝ → Tangent (Fin 2))
    {a b o : ℝ} (ho : o ∈ Ioo a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (ρ s).val) (X t).val.val t) :
    ∀ t ∈ Ioo a b, (recoveryChannel attach (ρ o).property.1
      (prepare_posDef binaryUniform (ρ o))).map (attach.map (ρ t).val) = (ρ t).val := by
  have hτ (t : ℝ) (_ : t ∈ Ioo a b) : (attach.map (ρ t).val).PosDef :=
    prepare_posDef binaryUniform (ρ t)
  apply (BKMFisherFamily.fisher_preservation_iff_reference_recovery attach ρ X ho hτ hd).mp
  intro t ht
  simp only [BKMFisherFamily.metricForm_eq_kuboMoriMetric]
  exact (metric_flag_sq kuboMoriMetric.val binaryUniform (ρ t) (X t)).symm

end BKMRecovery
