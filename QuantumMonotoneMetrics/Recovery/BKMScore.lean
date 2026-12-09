/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Examples.KuboMori
import Mathlib.Analysis.Calculus.MeanValue

/-! # The inverse BKM response under equality and integration on an interval -/

open Matrix Set
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace BKMFisherFamily

open QuantumMonotoneMetrics PetzPerspective PetzChannelMultiplicationOrder
  PetzMetricConverse PetzKuboMori

private theorem inverse_mulVec_eq_of_null_defect
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix m m ℂ} {N : Matrix n n ℂ}
    (hM : M.PosDef) (hN : N.PosDef) (C : Matrix n m ℂ)
    (hC : C * M * Cᴴ ≤ N) (v : m → ℂ)
    (hv : (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re =
      (star (C *ᵥ v) ⬝ᵥ (N⁻¹ *ᵥ (C *ᵥ v))).re) :
    M⁻¹ *ᵥ v = Cᴴ *ᵥ (N⁻¹ *ᵥ (C *ᵥ v)) := by
  have hD := Matrix.le_iff.mp (PetzCoMetric.inverse_congruence_le hM hN C hC)
  have hquad : star v ⬝ᵥ ((Cᴴ * N⁻¹ * C) *ᵥ v) =
      star (C *ᵥ v) ⬝ᵥ (N⁻¹ *ᵥ (C *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have hDre : (star v ⬝ᵥ ((M⁻¹ - Cᴴ * N⁻¹ * C) *ᵥ v)).re = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad, hv, sub_self]
  have hDim := (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg v)).2
  have hDz : star v ⬝ᵥ ((M⁻¹ - Cᴴ * N⁻¹ * C) *ᵥ v) = 0 :=
    Complex.ext hDre hDim.symm
  have hker := hD.dotProduct_mulVec_zero_iff.mp hDz
  rw [Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hker
  exact hker

/-- On a faithful rectangular channel, zero tangent BKM loss identifies the score
as the conjugate-transpose pullback of the output score in matrix coordinates. -/
theorem kuboMori_inverse_response_mulVec_eq_of_eq
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ : FaithfulDensity ι) (hτ : (Φ.map ρ.val).PosDef)
    (X : Tangent ι)
    (hX : metricForm kuboMori ρ X X =
      metricForm kuboMori (mapFaithful Φ ρ hτ) (mapTangent Φ X) (mapTangent Φ X)) :
    (responseMatrix kuboMori ρ.val)⁻¹ *ᵥ vectorize X.val.val =
      Φ.map.toMatrixᴴ *ᵥ ((responseMatrix kuboMori (Φ.map ρ.val))⁻¹ *ᵥ
        vectorize (Φ.map X.val.val)) := by
  have hbound := channel_responseMatrix_le kuboMori_operatorMonotone (fun _ ↦ kuboMori_pos)
    (fun _ ↦ kuboMori_symmetric) Φ ρ hτ
  have heq := inverse_mulVec_eq_of_null_defect
    (responseMatrix_posDef (fun _ ↦ kuboMori_pos) ρ.property.1)
    (responseMatrix_posDef (fun _ ↦ kuboMori_pos) hτ)
    Φ.map.toMatrix hbound (vectorize X.val.val) (by
      rw [toMatrix_vec]
      exact hX)
  rwa [toMatrix_vec] at heq

/-- The divided difference of the real logarithm, with its derivative at coincident points. -/
def logDividedDifference (x y : ℝ) : ℝ :=
  if x = y then x⁻¹ else (Real.log x - Real.log y) / (x - y)

/-- The logarithmic mean and the logarithm's divided difference are reciprocal
at all positive arguments, including repeated eigenvalues. -/
theorem inv_kuboMori_scaled_eq_logDividedDifference
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y * kuboMori (x / y))⁻¹ = logDividedDifference x y := by
  by_cases hxy : x = y
  · subst y
    simp [logDividedDifference, div_self hx.ne']
  · have hratio : x / y ≠ 1 := fun h ↦ hxy (((div_eq_iff hy.ne').mp h).trans (one_mul y))
    have hmean : y * ((x / y - 1) / Real.log (x / y)) =
        (x - y) / (Real.log x - Real.log y) := by
      rw [Real.log_div hx.ne' hy.ne', ← mul_div_assoc]
      congr 1
      field_simp [hy.ne']
    rw [logDividedDifference, ite_eq_right hxy, kuboMori_of_ne_one (div_pos hx hy) hratio,
      hmean, inv_div]

/-- At a diagonal density the inverse BKM response multiplies each matrix entry by
the corresponding log divided difference, for arbitrary matrix directions. -/
theorem kuboMori_inverse_response_diagonal
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : CencovPetz.Simplex ι) (X : Matrix ι ι ℂ) (i j : ι) :
    ((responseMatrix kuboMori (diagonalFaithful p).val)⁻¹ *ᵥ vectorize X) (i, j) =
      (logDividedDifference (p.p i) (p.p j) : ℂ) * X i j := by
  rw [responseMatrix_diagonal, inv_real_diagonal]
  · rw [mulVec_diagonal, inv_kuboMori_scaled_eq_logDividedDifference (p.pos i) (p.pos j)]
    rfl
  · intro k
    exact (mul_pos (p.pos k.2) (kuboMori_pos (div_pos (p.pos k.1) (p.pos k.2)))).ne'

/-- A fixed continuous linear pullback between the derivatives yields the same
pullback between the increments from every admissible reference. -/
theorem sub_eq_map_sub_of_hasDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (T : F →L[ℝ] E) (f : ℝ → E) (g g' : ℝ → F)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (T (g' t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    {o θ : ℝ} (ho : o ∈ Ioo a b) (hθ : θ ∈ Ioo a b) :
    f θ - f o = T (g θ - g o) := by
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r ↦ f r - T (g r)) 0 t := by
    simpa only [sub_self] using! (hf t ht).sub (T.hasFDerivAt.comp_hasDerivAt t (hg t ht))
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hzero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hzero t ht).deriv) hθ ho
  change f θ - T (g θ) = f o - T (g o) at hconst
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact hconst

/-- The matrix obtained by applying the inverse BKM response to an arbitrary direction. -/
def inverseResponse {ι : Type} [Fintype ι] [DecidableEq ι] (ρ X : Mat ι) : Mat ι :=
  Matrix.of fun i j ↦ ((responseMatrix kuboMori ρ)⁻¹ *ᵥ vectorize X) (i, j)

/-- Equality for one tangent gives an identity of matrices under the trace-dual channel. -/
theorem inverseResponse_eq_dual_of_metric_eq
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ : FaithfulDensity ι) (hτ : (Φ.map ρ.val).PosDef)
    (X : Tangent ι)
    (hX : metricForm kuboMori ρ X X =
      metricForm kuboMori (mapFaithful Φ ρ hτ) (mapTangent Φ X) (mapTangent Φ X)) :
    inverseResponse ρ.val X.val.val =
      Φ.map.dual (inverseResponse (Φ.map ρ.val) (Φ.map X.val.val)) := by
  have h := kuboMori_inverse_response_mulVec_eq_of_eq Φ ρ hτ X hX
  change vectorize (inverseResponse ρ.val X.val.val) =
    Φ.map.toMatrixᴴ *ᵥ vectorize (inverseResponse (Φ.map ρ.val) (Φ.map X.val.val)) at h
  rw [conjTranspose_toMatrix_vec Φ.cp] at h
  ext i j
  exact congrFun h (i, j)

open scoped Matrix.Norms.L2Operator Topology in
/-- A single channel recovering a differentiable state curve near a parameter preserves
its Fisher information at that parameter for any contractive quantum metric. -/
theorem metric_eq_of_locally_recovered_curve
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MonotoneMetricFamily) (Φ : CPTPMap ι κ ℂ) (Ψ : CPTPMap κ ι ℂ)
    (ρ : ℝ → FaithfulDensity ι) {t : ℝ} (X : Tangent ι)
    (hd : HasDerivAt (fun s ↦ (ρ s).val) X.val.val t)
    (hrec : ∀ᶠ s in 𝓝 t, Ψ.map (Φ.map (ρ s).val) = (ρ s).val)
    (hτ : (Φ.map (ρ t).val).PosDef) :
    G.g (ρ t) X X = G.g (mapFaithful Φ (ρ t) hτ) (mapTangent Φ X) (mapTangent Φ X) := by
  let L := ((Ψ.map.comp Φ.map).restrictScalars ℝ).toContinuousLinearMap
  have hc := L.hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s ↦ (ρ s).val) =ᶠ[𝓝 t] (fun s ↦ L (ρ s).val) :=
    Filter.EventuallyEq.symm hrec
  have ht : Ψ.map (Φ.map X.val.val) = X.val.val := (hc.congr_of_eventuallyEq he).unique hd
  have hbase : Ψ.map (Φ.map (ρ t).val) = (ρ t).val :=
    Filter.Eventually.self_of_nhds (x := t) hrec
  exact (G.metric_map_sq_of_recover Φ Ψ (ρ t) (mapFaithful Φ (ρ t) hτ)
    rfl hbase X (Subtype.ext (Subtype.ext ht))).symm

open scoped Matrix.Norms.L2Operator in
/-- If the two logarithm curves have their inverse-response derivatives, pointwise BKM
preservation gives a log-increment identity for every reference in the interval. -/
theorem log_sub_eq_dual_of_metric_eq
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ : ℝ → FaithfulDensity ι) (X : ℝ → Tangent ι)
    {a b : ℝ} (hτ : ∀ t ∈ Ioo a b, (Φ.map (ρ t).val).PosDef)
    (hX : ∀ t, ∀ ht : t ∈ Ioo a b, metricForm kuboMori (ρ t) (X t) (X t) =
      metricForm kuboMori (mapFaithful Φ (ρ t) (hτ t ht)) (mapTangent Φ (X t)) (mapTangent Φ (X t)))
    (hdρ : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ cfc Real.log (ρ s).val)
      (inverseResponse (ρ t).val (X t).val.val) t)
    (hdτ : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ cfc Real.log (Φ.map (ρ s).val))
      (inverseResponse (Φ.map (ρ t).val) (Φ.map (X t).val.val)) t)
    {o θ : ℝ} (ho : o ∈ Ioo a b) (hθ : θ ∈ Ioo a b) :
    cfc Real.log (ρ θ).val - cfc Real.log (ρ o).val =
      Φ.map.dual (cfc Real.log (Φ.map (ρ θ).val) - cfc Real.log (Φ.map (ρ o).val)) := by
  apply sub_eq_map_sub_of_hasDerivAt (Φ.map.dual.restrictScalars ℝ).toContinuousLinearMap
    _ _ _ _ hdτ ho hθ
  intro t ht
  exact (hdρ t ht).congr_deriv (inverseResponse_eq_dual_of_metric_eq Φ (ρ t) (hτ t ht) (X t)
    (hX t ht))

open scoped Matrix.Norms.L2Operator in
/-- The trace formula for faithful relative entropy is preserved by a log-increment identity. -/
theorem trace_log_sub_eq_of_dual
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : CPTPMap ι κ ℂ) (ρ σ : Mat ι)
    (hlog : cfc Real.log ρ - cfc Real.log σ =
      Φ.map.dual (cfc Real.log (Φ.map ρ) - cfc Real.log (Φ.map σ))) :
    (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      (Φ.map ρ * (cfc Real.log (Φ.map ρ) - cfc Real.log (Φ.map σ))).trace := by
  rw [hlog, ← MatrixMap.Dual.trace_eq]

open scoped Matrix.Norms.L2Operator in
/-- For a path diagonal in one fixed basis, the inverse BKM response gives the actual
matrix logarithm derivative, including at coincident eigenvalues. -/
theorem hasDerivAt_log_diagonal
    {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ → CencovPetz.Simplex ι)
    (v : ι → ℝ) (t : ℝ) (hp : ∀ i, HasDerivAt (fun s ↦ (p s).p i) (v i) t) :
    HasDerivAt (fun s ↦ cfc Real.log (diagonalFaithful (p s)).val)
      (inverseResponse (diagonalFaithful (p t)).val (diagonalMatrix v)) t := by
  have hentries : HasDerivAt (fun s i ↦ (Real.log ((p s).p i) : ℂ))
      (fun i ↦ ((v i / (p t).p i : ℝ) : ℂ)) t := by
    exact hasDerivAt_pi.mpr fun i ↦ ((hp i).log ((p t).pos i).ne').ofReal_comp
  let L := (diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hinv : inverseResponse (diagonalFaithful (p t)).val (diagonalMatrix v) =
      diagonal (fun i ↦ ((v i / (p t).p i : ℝ) : ℂ)) := by
    ext i j
    change ((responseMatrix _ _)⁻¹ *ᵥ vectorize _) (i, j) = _
    rw [kuboMori_inverse_response_diagonal]
    by_cases h : i = j
    · subst j
      simp [diagonalMatrix, logDividedDifference, div_eq_mul_inv, mul_comm]
    · simp [diagonalMatrix, h]
  rw [hinv]
  have hlog (s : ℝ) : cfc Real.log (diagonalFaithful (p s)).val =
      diagonal (fun i ↦ (Real.log ((p s).p i) : ℂ)) := by
    have hstate : (diagonalFaithful (p s)).val = diagonal (fun i ↦ ((p s).p i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [diagonalFaithful, diagonalMatrix]
      · simp [diagonalFaithful, diagonalMatrix, h]
    rw [hstate, cfc_real_diagonal]
  simp_rw [hlog]
  exact L.hasFDerivAt.comp_hasDerivAt t hentries

end BKMFisherFamily
