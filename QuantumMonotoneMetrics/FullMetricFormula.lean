/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.BinaryPairAnchor
import QuantumMonotoneMetrics.TangentDecomposition
import QuantumMonotoneMetrics.FaithfulSpectrum

/-!
# The matrix-entry formula for finite quantum monotone metrics

Binary normalization fixes the Fisher scale. The diagonal Fisher form and the
orthogonal pair terms give the same response denominator on every matrix entry.
Unitary covariance then gives the formula in every eigenbasis of a faithful state.
Measuring the unit real pair at binary states determines the response uniquely.
-/

noncomputable section

namespace PetzFullMetricFormula

open CencovPetz (Simplex fisherBilin)
open QuantumMonotoneMetrics PetzUnitaryCovariance PetzTangentDecomposition
open PetzBinaryPairAnchor PetzHomogeneousPairKernel PetzFlagPairSplitting

variable {α : Type} [Fintype α]

/-- The summand at an ordered pair of matrix indices in the Petz bilinear formula. -/
def metricEntryContribution (G : MonotoneMetricFamily) (p : Simplex α) (A B : Tangent α)
    (i j : α) : ℝ :=
  (star (A.val.val i j) * B.val.val i j).re /
    (p.p j * pairResponse G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j)))

private theorem metricEntryContribution_diagonal (G : MonotoneMetricFamily) (p : Simplex α)
    (A B : Tangent α) (i : α) :
    metricEntryContribution G p A B i i = (A.val.val i i).re * (B.val.val i i).re / p.p i := by
  have hA : A.val.val.IsHermitian := A.val.property
  have ha := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (hA.apply i i)
  simp [metricEntryContribution, Complex.mul_re, ha,
    div_self (p.p_ne_zero i), pairResponse_one]

/-- Reversing the matrix indices preserves the bilinear summand for Hermitian tangents. -/
theorem metricEntryContribution_swap (G : MonotoneMetricFamily) (p : Simplex α)
    (A B : Tangent α) (i j : α) :
    metricEntryContribution G p A B i j = metricEntryContribution G p A B j i := by
  have hA : A.val.val.IsHermitian := A.val.property
  have hB : B.val.val.IsHermitian := B.val.property
  have hden : p.p j * pairResponse G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j)) =
      p.p i * pairResponse G (p.p j / p.p i) (div_pos (p.pos j) (p.pos i)) := by
    have h := pairResponse_reciprocal G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j))
    simp only [one_div_div] at h
    rw [h, ← mul_assoc, mul_div_cancel₀ _ (p.p_ne_zero j)]
  unfold metricEntryContribution
  rw [hden, ← hA.apply i j, ← hB.apply i j, star_star]
  simp [Complex.mul_re]

section Ordered

variable [LinearOrder α]

private abbrev OrderedPair (α : Type) [LT α] := {p : α × α // p.1 < p.2}

private def pairPart (A : Tangent α) (q : OrderedPair α) : Tangent α :=
  pairTangent (ne_of_lt q.property) (A.val.val q.val.1 q.val.2)

private theorem metric_pairPart_of_ne (G : MonotoneMetricFamily) (p : Simplex α)
    (A B : Tangent α) {q r : OrderedPair α} (h : q ≠ r) :
    G.g (diagonalFaithful p) (pairPart A q) (pairPart B r) = 0 := by
  apply metric_distinct_pairs_orthogonal G p (ne_of_lt q.property) (ne_of_lt r.property)
  · exact fun e ↦ h (Subtype.ext e)
  · intro e
    have hfirst := congrArg Prod.fst e
    have hsecond := congrArg Prod.snd e
    change q.val.1 = r.val.2 at hfirst
    change q.val.2 = r.val.1 at hsecond
    have hlt := q.property
    change q.val.1 < q.val.2 at hlt
    rw [hfirst, hsecond] at hlt
    exact (not_lt_of_gt r.property) hlt

private theorem metric_eq_diagonal_add_pairs (G : MonotoneMetricFamily) (p : Simplex α)
    (A B : Tangent α) :
    G.g (diagonalFaithful p) A B =
      G.g (diagonalFaithful p) (diagonalTangent (tangentDiagonal A))
        (diagonalTangent (tangentDiagonal B)) +
      ∑ q : OrderedPair α, G.g (diagonalFaithful p) (pairPart A q) (pairPart B q) := by
  conv_lhs => rw [tangent_eq_diagonal_add_pairs A, tangent_eq_diagonal_add_pairs B]
  change G.g (diagonalFaithful p)
    (diagonalTangent (tangentDiagonal A) + ∑ q : OrderedPair α, pairPart A q)
    (diagonalTangent (tangentDiagonal B) + ∑ q : OrderedPair α, pairPart B q) = _
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_add_distrib]
  have hLeft : ∀ q : OrderedPair α,
      G.g (diagonalFaithful p) (pairPart A q) (diagonalTangent (tangentDiagonal B)) = 0 :=
    fun q ↦ metric_pair_diagonal_orthogonal G p (ne_of_lt q.property) _ _
  have hRight : ∀ q : OrderedPair α,
      G.g (diagonalFaithful p) (diagonalTangent (tangentDiagonal A)) (pairPart B q) = 0 := by
    intro q
    rw [G.symm]
    exact metric_pair_diagonal_orthogonal G p (ne_of_lt q.property) _ _
  simp only [hLeft, hRight, Finset.sum_const_zero, add_zero, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  apply Finset.sum_eq_single q
  · intro r _ hr
    exact metric_pairPart_of_ne G p A B hr
  · exact fun h ↦ (h (Finset.mem_univ q)).elim

private theorem metric_pairPart_eq_metricEntryContribution (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4) (p : Simplex α)
    (A B : Tangent α) (q : OrderedPair α) :
    G.g (diagonalFaithful p) (pairPart A q) (pairPart B q) =
      2 * metricEntryContribution G p A B q.val.1 q.val.2 := by
  simp only [pairPart, metric_pair_eq_pairKernel, pairKernel_eq_fisherScale_div_response,
    uniformScalar_eq_binary, hNorm]
  unfold metricEntryContribution
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem sum_orderedPair (f : α → α → ℝ) :
    (∑ q : OrderedPair α, f q.val.1 q.val.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j ↦ if i < j then f i j else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun q : α × α ↦ f q.1 q.2)).symm

private theorem sum_eq_diagonal_add_pairs (f : α → α → ℝ) (hSymm : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ q : OrderedPair α, 2 * f q.val.1 q.val.2 := by
  have hEntry (i j : α) : f i j = (if i = j then f i i else 0) +
      ((if i < j then f i j else 0) + (if j < i then f j i else 0)) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp
    · simp [hji, ne_of_gt hji, not_lt_of_gt hji, hSymm i j]
  calc
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, ((if i = j then f i i else 0) +
        ((if i < j then f i j else 0) + (if j < i then f j i else 0)))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hEntry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      have hSwap : (∑ i, ∑ j, if j < i then f j i else 0) =
          ∑ i, ∑ j, if i < j then f i j else 0 := Finset.sum_comm
      rw [hSwap, ← sum_orderedPair (f := f), ← two_mul, Finset.mul_sum]

end Ordered

/-- A normalized quantum monotone metric at a diagonal state is the bilinear sum over matrix
entries with Petz's inverse response weights. -/
theorem metric_diagonal_eq_sum_pairResponse (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4) (p : Simplex α)
    (A B : Tangent α) :
    G.g (diagonalFaithful p) A B =
      ∑ i, ∑ j, (star (A.val.val i j) * B.val.val i j).re /
        (p.p j * pairResponse G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j))) := by
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  change G.g (diagonalFaithful p) A B = ∑ i, ∑ j, metricEntryContribution G p A B i j
  rw [metric_eq_diagonal_add_pairs, diagonal_eq_fisher G hNorm,
    sum_eq_diagonal_add_pairs _ (metricEntryContribution_swap G p A B)]
  simp only [metricEntryContribution_diagonal, metric_pairPart_eq_metricEntryContribution G hNorm]
  rfl

variable [DecidableEq α]

/-- The matrix-entry formula holds in any eigenbasis of a faithful state, with the tangents
expressed in the same basis. -/
theorem metric_eq_sum_pairResponse_of_diagonalization (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4)
    (ρ : FaithfulDensity α) (p : Simplex α) (U : Matrix.unitaryGroup α ℂ)
    (hρ : conjugateState U (diagonalFaithful p) = ρ) (A B : Tangent α) :
    let A' := conjugateTangent U⁻¹ A
    let B' := conjugateTangent U⁻¹ B
    G.g ρ A B =
      ∑ i, ∑ j, (star (A'.val.val i j) * B'.val.val i j).re /
        (p.p j * pairResponse G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j))) := by
  have h := metric_unitary G U (diagonalFaithful p)
    (conjugateTangent U⁻¹ A) (conjugateTangent U⁻¹ B)
  have hInverse (T : Tangent α) : conjugateTangent U (conjugateTangent U⁻¹ T) = T := by
    simpa only [inv_inv] using inverse_conjugateTangent U⁻¹ T
  simp only [hInverse, hρ] at h
  exact h.trans (metric_diagonal_eq_sum_pairResponse G hNorm p _ _)

/-- Every faithful state has the Petz matrix-entry metric formula in its orthonormal eigenbasis. -/
theorem metric_eq_sum_pairResponse (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4)
    (ρ : FaithfulDensity α) (A B : Tangent α) :
    let p := faithfulSpectrum ρ
    let U := faithfulEigenvectorUnitary ρ
    let A' := conjugateTangent U⁻¹ A
    let B' := conjugateTangent U⁻¹ B
    G.g ρ A B =
      ∑ i, ∑ j, (star (A'.val.val i j) * B'.val.val i j).re /
        (p.p j * pairResponse G (p.p i / p.p j) (div_pos (p.pos i) (p.pos j))) :=
  metric_eq_sum_pairResponse_of_diagonalization G hNorm ρ _ _
    (conjugateState_faithfulSpectrum ρ) A B

/-- Equal positive ratios have equal responses for any witnesses of positivity. -/
theorem pairResponse_congr (G : MonotoneMetricFamily) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : x = y) :
    pairResponse G x hx = pairResponse G y hy := by
  subst y
  rfl

/-- A symmetric response giving the matrix-entry metric formula on binary states is determined
on the positive real axis. -/
theorem pairResponse_unique_of_binary_formula (G : MonotoneMetricFamily)
    (hNorm : G.g binaryUniform binaryDifference binaryDifference = 4) (f : ℝ → ℝ)
    (hSymm : ∀ t : ℝ, 0 < t → f t = t * f (1 / t))
    (hFormula : ∀ (p : Simplex (Fin 2)) (A : Tangent (Fin 2)),
      G.g (diagonalFaithful p) A A =
        ∑ i, ∑ j, (star (A.val.val i j) * A.val.val i j).re / (p.p j * f (p.p i / p.p j)))
    (t : ℝ) (ht : 0 < t) : f t = pairResponse G t ht := by
  let p := binarySimplex (t / (t + 1)) (div_pos ht (by positivity))
    ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right t zero_lt_one))
  have hRatio : p.p 0 / p.p 1 = t := by
    have h₀ : p.p 0 = t / (t + 1) := rfl
    have h₁ : p.p 1 = 1 / (t + 1) := by
      change 1 - t / (t + 1) = 1 / (t + 1)
      field_simp
      ring
    rw [h₀, h₁]
    field_simp
  let X := pairTangent (i := (0 : Fin 2)) (j := 1) (by decide) 1
  have h₀₀ : X.val.val 0 0 = 0 := by simp [X, pairTangent_val]
  have h₀₁ : X.val.val 0 1 = 1 := by simp [X]
  have h₁₀ : X.val.val 1 0 = 1 := by simp [X, pairTangent_val]
  have h₁₁ : X.val.val 1 1 = 0 := by simp [X, pairTangent_val]
  have hDen : p.p 1 * f (p.p 0 / p.p 1) = p.p 0 * f (p.p 1 / p.p 0) := by
    have h := hSymm (p.p 0 / p.p 1) (div_pos (p.pos 0) (p.pos 1))
    rw [one_div_div] at h
    rw [h, ← mul_assoc, mul_div_cancel₀ _ (p.p_ne_zero 1)]
  have hCandidate := hFormula p X
  simp only [Fin.sum_univ_two, h₀₀, h₀₁, h₁₀, h₁₁, star_zero, star_one, zero_mul,
    one_mul, Complex.zero_re, Complex.one_re, zero_div, zero_add, add_zero] at hCandidate
  rw [← hDen, ← add_div, one_add_one_eq_two] at hCandidate
  have hActual : G.g (diagonalFaithful p) X X =
      2 / (p.p 1 * pairResponse G (p.p 0 / p.p 1) (div_pos (p.pos 0) (p.pos 1))) := by
    simp only [X, metric_pair_eq_pairKernel, pairKernel_eq_fisherScale_div_response,
      uniformScalar_eq_binary, hNorm]
    norm_num
  have hEq := hCandidate.symm.trans hActual
  have hf : f (p.p 0 / p.p 1) =
      pairResponse G (p.p 0 / p.p 1) (div_pos (p.pos 0) (p.pos 1)) := by
    apply mul_left_cancel₀ (p.p_ne_zero 1)
    apply inv_injective
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (by simpa only [div_eq_mul_inv] using hEq)
  have hResp := pairResponse_congr G (div_pos (p.pos 0) (p.pos 1)) ht hRatio
  exact (congrArg f hRatio).symm.trans (hf.trans hResp)

end PetzFullMetricFormula
