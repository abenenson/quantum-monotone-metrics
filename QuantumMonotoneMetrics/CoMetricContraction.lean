/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Analysis.Matrix.Order

/-! # The inverse quadratic form of a positive-definite matrix under a transfer matrix -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace PetzCoMetric

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A rectangular bound on positive-definite matrices reverses under inverse quadratic forms. -/
theorem inverse_congruence_le {M : Matrix m m ℂ} {N : Matrix n n ℂ}
    (hM : M.PosDef) (hN : N.PosDef) (V : Matrix n m ℂ)
    (h : V * M * Vᴴ ≤ N) : Vᴴ * N⁻¹ * V ≤ M⁻¹ := by
  let := hM.isUnit.invertible
  let := hN.isUnit.invertible
  have hblock : (fromBlocks M⁻¹ Vᴴ V N).PosSemidef := by
    have hi := (PosDef.fromBlocks₁₁ Vᴴ N hM.inv).2
    simpa only [conjTranspose_conjTranspose, inv_inv_of_invertible] using hi (by
      simpa only [conjTranspose_conjTranspose, inv_inv_of_invertible] using Matrix.le_iff.mp h)
  have h' := (PosDef.fromBlocks₂₂ M⁻¹ Vᴴ hN).1
  exact Matrix.le_iff.mpr (by simpa only [conjTranspose_conjTranspose] using h' (by simpa using hblock))

/-- The rectangular order inequality contracts the associated real inverse quadratic length. -/
theorem inverse_quadratic_le {M : Matrix m m ℂ} {N : Matrix n n ℂ}
    (hM : M.PosDef) (hN : N.PosDef) (V : Matrix n m ℂ)
    (h : V * M * Vᴴ ≤ N) (x : m → ℂ) :
    (star (V *ᵥ x) ⬝ᵥ (N⁻¹ *ᵥ (V *ᵥ x))).re ≤ (star x ⬝ᵥ (M⁻¹ *ᵥ x)).re := by
  have h' := (Matrix.le_iff.mp (inverse_congruence_le hM hN V h)).re_dotProduct_nonneg x
  change 0 ≤ (star x ⬝ᵥ ((M⁻¹ - Vᴴ * N⁻¹ * V) *ᵥ x)).re at h'
  have hquad : star x ⬝ᵥ ((Vᴴ * N⁻¹ * V) *ᵥ x) =
      star (V *ᵥ x) ⬝ᵥ (N⁻¹ *ᵥ (V *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  rwa [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hquad] at h'

end PetzCoMetric
