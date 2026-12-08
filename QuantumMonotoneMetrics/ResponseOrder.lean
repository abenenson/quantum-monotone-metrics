/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.PerspectiveCompression
import QuantumMonotoneMetrics.HomogeneousPairKernel

/-! # Recovering Loewner order from inverse response quadratic forms -/

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace PetzResponseOrder

open QuantumMonotoneMetrics PetzHomogeneousPairKernel

/-- The canonical response on the positive half-line, extended by zero for functional calculus. -/
def response (G : MonotoneMetricFamily) (t : ℝ) : ℝ :=
  if ht : 0 < t then pairResponse G t ht else 0

/-- On positive arguments the total response agrees with the recovered metric response. -/
theorem response_of_pos (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) :
    response G t = pairResponse G t ht := by simp [response, ht]

/-- The eigenvalues relevant to positive-operator monotonicity see a strictly positive response. -/
theorem response_pos (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) : 0 < response G t := by
  rw [response_of_pos G t ht]
  exact pairResponse_pos G t ht

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Evaluate an inverse response as a weighted sum of the squared eigenvector coordinates. -/
theorem inverse_response_rayleigh (f : ℝ → ℝ) {A : Mat α} (hA : A.PosDef) (v : α → ℂ) :
    (star v ⬝ᵥ (cfc (fun t ↦ (f t)⁻¹) A *ᵥ v)).re =
      let w := star (hA.isHermitian.eigenvectorUnitary : Mat α) *ᵥ v
      ∑ i, (star (w i) * w i).re / f (hA.isHermitian.eigenvalues i) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let w := star (U : Mat α) *ᵥ v
  let d := fun i ↦ ((f (hA.isHermitian.eigenvalues i))⁻¹ : ℝ)
  rw [hA.isHermitian.cfc_eq]
  change (star v ⬝ᵥ (((U : Mat α) * diagonal (fun i ↦ (d i : ℂ)) * star (U : Mat α)) *ᵥ v)).re =
    ∑ i, (star (w i) * w i).re / f (hA.isHermitian.eigenvalues i)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hstar : star w = star v ᵥ* (U : Mat α) := by
    rw [show w = (U : Mat α)ᴴ *ᵥ v from rfl, star_mulVec, conjTranspose_conjTranspose]
  rw [← hstar]
  change (star w ⬝ᵥ (diagonal (fun i ↦ (d i : ℂ)) *ᵥ w)).re = _
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq, Pi.star_apply]
    rw [← mul_assoc, mul_comm (star (w i)) _, mul_assoc, div_eq_mul_inv]
    simp [Complex.mul_re, d, mul_comm]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

private theorem ringInverse_recip {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {A : Mat α} (hA : A.PosDef) :
    Ring.inverse (cfc (fun t ↦ (f t)⁻¹) A) = cfc f A := by
  have hne : ∀ x ∈ spectrum ℝ A, (f x)⁻¹ ≠ 0 := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact inv_ne_zero (hf _ (hA.eigenvalues_pos i)).ne'
  simpa only [inv_inv] using (cfc_inv (fun t ↦ (f t)⁻¹) A hne
    (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint).symm

/-- Inverse-response length inequalities in every vector direction imply the operator
inequality, without commutation or a regularity assumption on the scalar function. -/
theorem cfc_le_of_inverse_rayleigh {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {A B : Mat α} (hA : A.PosDef) (hB : B.PosDef)
    (hlen : ∀ v : α → ℂ, (star v ⬝ᵥ (cfc (fun t ↦ (f t)⁻¹) B *ᵥ v)).re ≤
      (star v ⬝ᵥ (cfc (fun t ↦ (f t)⁻¹) A *ᵥ v)).re) : cfc f A ≤ cfc f B := by
  let g := fun t ↦ (f t)⁻¹
  have hg : ∀ t > 0, 0 < g t := fun t ht ↦ inv_pos.mpr (hf t ht)
  have hP := PetzPerspective.cfc_posDef hg hA
  have hQ := PetzPerspective.cfc_posDef hg hB
  have hM : (cfc g A - cfc g B).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  have hle : cfc g B ≤ cfc g A := by
    apply Matrix.le_iff.mpr
    apply PosSemidef.of_dotProduct_mulVec_nonneg hM
    intro v
    apply Complex.nonneg_iff.mpr
    refine ⟨?_, (hM.im_star_dotProduct_mulVec_self v).symm⟩
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
    exact sub_nonneg.mpr (hlen v)
  have hh := CStarAlgebra.ringInverse_le_ringInverse hle hQ.isStrictlyPositive
  simpa only [g, ringInverse_recip hf hA, ringInverse_recip hf hB] using hh

end PetzResponseOrder
