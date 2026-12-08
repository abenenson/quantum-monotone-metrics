/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.OperatorPerspective
import QuantumMonotoneMetrics.ChannelMultiplicationOrder
import QuantumMonotoneMetrics.CoMetricContraction
import QuantumMonotoneMetrics.FisherRestriction

/-! # Petz metrics contract under every rectangular CPTP map with faithful output -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace PetzMetricConverse

open QuantumMonotoneMetrics PetzPerspective PetzChannelMultiplicationOrder

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The transfer matrix associated to the Petz response at a density. -/
def responseMatrix (f : ℝ → ℝ) (ρ : Mat α) : Mat (α × α) :=
  perspective f (leftMultiplication ρ) (rightMultiplication ρ)

/-- A positive response gives a positive-definite transfer matrix at faithful densities. -/
theorem responseMatrix_posDef {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {ρ : Mat α} (hρ : ρ.PosDef) : (responseMatrix f ρ).PosDef :=
  perspective_posDef hf (leftMultiplication_posDef hρ) (rightMultiplication_posDef hρ)

private def vectorizeTangent : Tangent α →ₗ[ℝ] (α × α → ℂ) where
  toFun A := vectorize A.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq α] in
private theorem vectorizeTangent_ne_zero {A : Tangent α} (hA : A ≠ 0) :
    vectorizeTangent A ≠ 0 := by
  intro h
  apply hA
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  exact congrFun h (i, j)

private def weightedPairing (J : Mat (α × α)) :
    (α × α → ℂ) →ₗ[ℝ] (α × α → ℂ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ (star x ⬝ᵥ (J *ᵥ y)).re
      map_add' y z := by rw [mulVec_add, dotProduct_add, Complex.add_re]
      map_smul' r y := by rw [mulVec_smul, dotProduct_smul, Complex.real_smul, Complex.mul_re]; simp }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (star (x + y) ⬝ᵥ (J *ᵥ z)).re =
      (star x ⬝ᵥ (J *ᵥ z)).re + (star y ⬝ᵥ (J *ᵥ z)).re
    rw [star_add, add_dotProduct, Complex.add_re]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change (star (r • x) ⬝ᵥ (J *ᵥ y)).re = r * (star x ⬝ᵥ (J *ᵥ y)).re
    rw [star_smul, star_trivial, smul_dotProduct, Complex.real_smul, Complex.mul_re]
    simp

/-- The real bilinear Petz pairing on traceless Hermitian tangents. -/
def metricForm (f : ℝ → ℝ) (ρ : FaithfulDensity α) : LinearMap.BilinForm ℝ (Tangent α) :=
  (weightedPairing (responseMatrix f ρ.val)⁻¹).compl₁₂ vectorizeTangent vectorizeTangent

/-- Evaluate the metric through the inverse response transfer matrix. -/
theorem metricForm_eval (f : ℝ → ℝ) (ρ : FaithfulDensity α) (A B : Tangent α) :
    metricForm f ρ A B =
      (star (vectorize A.val.val) ⬝ᵥ ((responseMatrix f ρ.val)⁻¹ *ᵥ vectorize B.val.val)).re :=
  rfl

/-- The Petz pairing is symmetric. -/
theorem metricForm_symm {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    (ρ : FaithfulDensity α) (A B : Tangent α) : metricForm f ρ A B = metricForm f ρ B A := by
  have hJ := (responseMatrix_posDef hf ρ.property.1).inv.isHermitian
  simpa only [metricForm_eval, Complex.star_def, Complex.conj_re] using
    congrArg Complex.re (hJ.star_dotProduct_mulVec_comm (vectorize A.val.val) (vectorize B.val.val))

/-- The Petz pairing has positive squared length on every nonzero tangent. -/
theorem metricForm_pos {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    (ρ : FaithfulDensity α) (A : Tangent α) (hA : A ≠ 0) : 0 < metricForm f ρ A A :=
  (responseMatrix_posDef hf ρ.property.1).inv.re_dotProduct_pos (vectorizeTangent_ne_zero hA)

/-- The response transfer matrices satisfy the channel inequality in Löwner order. -/
theorem channel_responseMatrix_le {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {β : Type} [Fintype β] [DecidableEq β] (Φ : CPTPMap α β ℂ)
    (ρ : FaithfulDensity α) (hσ : (Φ.map ρ.val).PosDef) :
    Φ.map.toMatrix * responseMatrix f ρ.val * Φ.map.toMatrixᴴ ≤
      responseMatrix f (Φ.map ρ.val) :=
  perspective_transformer hf hfpos hsymm (leftMultiplication_posDef ρ.property.1)
    (rightMultiplication_posDef ρ.property.1) (leftMultiplication_posDef hσ)
    (rightMultiplication_posDef hσ) Φ.map.toMatrix
    (channel_leftMultiplication_le Φ ρ.val ρ.property.1 hσ)
    (channel_rightMultiplication_le Φ ρ.val ρ.property.1 hσ)

/-- The Petz pairing contracts for any rectangular CPTP map at a faithful output. -/
theorem metricForm_monotone {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {β : Type} [Fintype β] [DecidableEq β] (Φ : CPTPMap α β ℂ)
    (ρ : FaithfulDensity α) (A : Tangent α) (hσ : (Φ.map ρ.val).PosDef) :
    metricForm f (mapFaithful Φ ρ hσ) (mapTangent Φ A) (mapTangent Φ A) ≤ metricForm f ρ A A := by
  have hM := responseMatrix_posDef hfpos ρ.property.1
  have hN := responseMatrix_posDef hfpos hσ
  have h := PetzCoMetric.inverse_quadratic_le hM hN Φ.map.toMatrix
    (channel_responseMatrix_le hf hfpos hsymm Φ ρ hσ) (vectorize A.val.val)
  rw [toMatrix_vec] at h
  exact h

/-- A positive symmetric operator-monotone response produces a channel-monotone metric family. -/
def metricFamily (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t)) :
    MonotoneMetricFamily := by
  refine
    { g := fun {ι} _ ρ ↦ @metricForm ι _ (Classical.decEq ι) f ρ
      symm := ?_
      pos := ?_
      monotone := ?_ }
  · intro ι _ ρ A B
    exact @metricForm_symm ι _ (Classical.decEq ι) f hfpos ρ A B
  · intro ι _ ρ A hA
    exact @metricForm_pos ι _ (Classical.decEq ι) f hfpos ρ A hA
  · intro ι κ _ _ hEq Φ ρ A hσ
    have hChoice : hEq = Classical.decEq ι := Subsingleton.elim _ _
    subst hEq
    exact @metricForm_monotone ι _ (Classical.decEq ι) f hf hfpos hsymm
      κ _ (Classical.decEq κ) Φ ρ A hσ

/-- The response on diagonal densities is diagonal on the matrix-unit basis. -/
theorem responseMatrix_diagonal (f : ℝ → ℝ) (p : CencovPetz.Simplex α) :
    responseMatrix f (diagonalFaithful p).val =
      diagonal (fun i : α × α ↦ ((p.p i.2 * f (p.p i.1 / p.p i.2) : ℝ) : ℂ)) := by
  have hρ : (diagonalFaithful p).val = diagonal (fun i ↦ (p.p i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagonalFaithful, diagonalMatrix]
    · simp [diagonalFaithful, diagonalMatrix, h]
  have hL :
      leftMultiplication (diagonalFaithful p).val = diagonal (fun i : α × α ↦ (p.p i.1 : ℂ)) := by
    rw [leftMultiplication, hρ, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [mul_one]
  have hR :
      rightMultiplication (diagonalFaithful p).val = diagonal (fun i : α × α ↦ (p.p i.2 : ℂ)) := by
    rw [rightMultiplication, hρ, diagonal_transpose, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [one_mul]
  rw [responseMatrix, hL, hR]
  exact perspective_real_diagonal f _ _ fun i ↦ p.pos i.2

/-- On a faithful diagonal density, the constructed pairing has the Petz entry formula. -/
theorem metricForm_diagonal (f : ℝ → ℝ) (hfpos : ∀ t > 0, 0 < f t)
    (p : CencovPetz.Simplex α) (A B : Tangent α) :
    metricForm f (diagonalFaithful p) A B =
      ∑ i, ∑ j, (star (A.val.val i j) * B.val.val i j).re /
        (p.p j * f (p.p i / p.p j)) := by
  rw [metricForm_eval, responseMatrix_diagonal, inv_real_diagonal]
  · change Complex.reLm (star (vectorize A.val.val) ⬝ᵥ
      (diagonal _ *ᵥ vectorize B.val.val)) = _
    simp only [dotProduct, mulVec_diagonal, vectorize, Matrix.vec, transpose_apply, Pi.star_apply,
      map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hTerm (a b : ℂ) (r : ℝ) :
        (star a * ((r⁻¹ : ℝ) * b)).re = (star a * b).re / r := by
      rw [mul_left_comm (star a), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, div_eq_mul_inv, mul_comm]
    exact hTerm _ _ _
  · intro i
    exact (mul_pos (p.pos i.2) (hfpos _ (div_pos (p.pos i.1) (p.pos i.2)))).ne'

omit [DecidableEq α] in
/-- The bundled metric evaluates to the Petz entry formula at every diagonal density. -/
theorem metricFamily_diagonal (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    (p : CencovPetz.Simplex α) (A B : Tangent α) :
    (metricFamily f hf hfpos hsymm).g (diagonalFaithful p) A B =
      ∑ i, ∑ j, (star (A.val.val i j) * B.val.val i j).re / (p.p j * f (p.p i / p.p j)) :=
  @metricForm_diagonal α _ (Classical.decEq α) f hfpos p A B

/-- Normalizing the scalar response at one gives the binary Fisher normalization. -/
theorem metricFamily_normalized (f : ℝ → ℝ) (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    (hf1 : f 1 = 1) :
    (metricFamily f hf hfpos hsymm).g binaryUniform binaryDifference binaryDifference = 4 := by
  rw [binaryUniform, metricFamily_diagonal]
  simp only [binaryDifference_matrix, Fin.sum_univ_two]
  norm_num [hf1, Matrix.diagonal]

end PetzMetricConverse
