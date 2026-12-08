/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.PerspectiveCompression

/-! # The operator perspective and its rectangular transformer inequality -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace PetzPerspective

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Normalize the first operand by the positive square root of the second operand. -/
def normalize (A B : Matrix m m ℂ) : Matrix m m ℂ :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

/-- The perspective with scalar value (b f(a/b)) at positive scalar operands. -/
def perspective (f : ℝ → ℝ) (A B : Matrix m m ℂ) : Matrix m m ℂ :=
  CFC.sqrt B * cfc f (normalize A B) * CFC.sqrt B

private theorem sqrt_posDef {A : Matrix m m ℂ} (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef

private theorem normalize_posDef {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (normalize A B).PosDef := by
  let S := CFC.sqrt B
  have hS : S.PosDef := sqrt_posDef hB
  simpa only [normalize, hS.inv.isHermitian.eq] using
    hA.conjTranspose_mul_mul_same hS.inv.mulVec_injective

/-- The perspective is positive definite when both operands and the response are positive. -/
theorem perspective_posDef {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) : (perspective f A B).PosDef := by
  have hS := sqrt_posDef hB
  simpa only [perspective, hS.isHermitian.eq] using
    (cfc_posDef hf (normalize_posDef hA hB)).conjTranspose_mul_mul_same hS.mulVec_injective

private theorem cancel_root {S W : Matrix m m ℂ} [Invertible S] :
    S * (S⁻¹ * W * S⁻¹) * S = W := by
  calc
    _ = (S * S⁻¹) * W * (S⁻¹ * S) := by noncomm_ring
    _ = W := by rw [mul_inv_of_invertible, inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_one]

private theorem cancel_inv_root {S W : Matrix m m ℂ} [Invertible S] :
    S⁻¹ * (S * W * S) * S⁻¹ = W := by
  simpa only [inv_inv_of_invertible] using (cancel_root (S := S⁻¹) (W := W))

/-- Simultaneous rectangular congruence bounds lift to the operator perspective. -/
theorem perspective_transformer {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {A B : Matrix m m ℂ} {C D : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef)
    (V : Matrix n m ℂ) (hAC : V * A * Vᴴ ≤ C) (hBD : V * B * Vᴴ ≤ D) :
    V * perspective f A B * Vᴴ ≤ perspective f C D := by
  let S := CFC.sqrt B
  let T := CFC.sqrt D
  have hS : S.PosDef := sqrt_posDef hB
  have hT : T.PosDef := sqrt_posDef hD
  let := hS.isUnit.invertible
  let := hT.isUnit.invertible
  let X := S * Vᴴ * T⁻¹
  have hXX (M : Matrix m m ℂ) :
      Xᴴ * M * X = T⁻¹ * (V * (S * M * S) * Vᴴ) * T⁻¹ := by
    simp only [X, conjTranspose_mul, hT.inv.isHermitian.eq, conjTranspose_conjTranspose,
      hS.isHermitian.eq, Matrix.mul_assoc]
  have hSandwichB : T⁻¹ * (V * B * Vᴴ) * T⁻¹ ≤ T⁻¹ * D * T⁻¹ := by
    simpa only [hT.inv.isHermitian.eq] using congr_le_congr hBD T⁻¹
  have hSandwichA : T⁻¹ * (V * A * Vᴴ) * T⁻¹ ≤ T⁻¹ * C * T⁻¹ := by
    simpa only [hT.inv.isHermitian.eq] using congr_le_congr hAC T⁻¹
  have hX : Xᴴ * X ≤ (1 : Matrix n n ℂ) := by
    rw [← Matrix.mul_one Xᴴ, hXX, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    refine hSandwichB.trans_eq ?_
    rw [← CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
    change T⁻¹ * (T * T) * T⁻¹ = 1
    simpa only [Matrix.mul_one] using (cancel_inv_root (S := T) (W := 1))
  have hXD : Xᴴ * normalize A B * X ≤ normalize C D := by
    rw [hXX]
    change T⁻¹ * (V * (S * (S⁻¹ * A * S⁻¹) * S) * Vᴴ) * T⁻¹ ≤ T⁻¹ * C * T⁻¹
    rw [cancel_root]
    exact hSandwichA
  have hj := contraction_jensen hf hfpos hsymm (normalize_posDef hA hB)
    (normalize_posDef hC hD) X hX hXD
  have h := congr_le_congr hj T
  rw [hT.isHermitian.eq, hXX] at h
  change T * (T⁻¹ * (V * (S * cfc f (normalize A B) * S) * Vᴴ) * T⁻¹) * T ≤
    T * cfc f (normalize C D) * T at h
  simpa only [cancel_root, perspective] using h

/-- The finite-dimensional functional calculus acts entrywise on real diagonal matrices. -/
theorem cfc_real_diagonal (f : ℝ → ℝ) (a : m → ℝ) :
    cfc f (diagonal (fun i ↦ (a i : ℂ))) = diagonal (fun i ↦ (f (a i) : ℂ)) := by
  let A := diagonal (fun i ↦ (a i : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  apply Matrix.ext_of_mulVec_single
  intro i
  let e : Matrix m (Fin 1) ℂ := Matrix.of fun j _ ↦ (Pi.single i 1 : m → ℂ) j
  let B : Matrix (Fin 1) (Fin 1) ℂ := a i • 1
  have hB : B.IsHermitian := by
    simp [B, Matrix.IsHermitian]
  have hAB : A * e = e * B := by
    ext j k
    fin_cases k
    by_cases h : j = i
    · subst j
      simp [A, B, e, Matrix.mul_apply, Pi.single_apply]
    · simp [A, B, e, Matrix.mul_apply, Pi.single_apply, h]
  have hscalar : cfc f B = f (a i) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simpa only [B, Algebra.algebraMap_eq_smul_one] using
      (cfc_algebraMap (A := Matrix (Fin 1) (Fin 1) ℂ) (a i) f)
  have h := cfc_intertwine hA hB e hAB f
  rw [hscalar] at h
  funext j
  have hj := congrArg (fun M : Matrix m (Fin 1) ℂ ↦ M j 0) h
  rw [diagonal_mulVec_single]
  simpa [e, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hj

/-- The inverse of a real diagonal matrix with nonzero entries is the diagonal of reciprocals. -/
theorem inv_real_diagonal (a : m → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagonal (fun i ↦ (a i : ℂ)))⁻¹ = diagonal (fun i ↦ (((a i)⁻¹ : ℝ) : ℂ)) := by
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal]
  have hfun : (fun i ↦ (((a i)⁻¹ : ℝ) : ℂ) * (a i : ℂ)) = fun _ ↦ (1 : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ha i), Complex.ofReal_one]
  rw [hfun, diagonal_one]

/-- At two positive real diagonals the perspective evaluates their scalar ratios entrywise. -/
theorem perspective_real_diagonal (f : ℝ → ℝ) (a b : m → ℝ) (hb : ∀ i, 0 < b i) :
    perspective f (diagonal (fun i ↦ (a i : ℂ))) (diagonal (fun i ↦ (b i : ℂ))) =
      diagonal (fun i ↦ ((b i * f (a i / b i) : ℝ) : ℂ)) := by
  have hB : (diagonal fun i ↦ (b i : ℂ)).PosDef :=
    PosDef.diagonal (fun i ↦ by exact_mod_cast hb i)
  have hbsqrt (i : m) : 0 < Real.sqrt (b i) := Real.sqrt_pos.mpr (hb i)
  have hS : CFC.sqrt (diagonal fun i ↦ (b i : ℂ)) =
      diagonal (fun i ↦ (Real.sqrt (b i) : ℂ)) := by
    rw [CFC.sqrt_eq_real_sqrt _ hB.posSemidef.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
      cfc_real_diagonal]
  have hInv : (diagonal (fun i ↦ (Real.sqrt (b i) : ℂ)))⁻¹ =
      diagonal (fun i ↦ (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ)) :=
    inv_real_diagonal _ fun i ↦ (hbsqrt i).ne'
  have hNormalize : normalize (diagonal (fun i ↦ (a i : ℂ))) (diagonal (fun i ↦ (b i : ℂ))) =
      diagonal (fun i ↦ ((a i / b i : ℝ) : ℂ)) := by
    rw [normalize, hS, hInv, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_comm ((Real.sqrt (b i))⁻¹) (a i), mul_assoc, ← mul_inv, ← pow_two,
      Real.sq_sqrt (hb i).le, div_eq_mul_inv]
  rw [perspective, hNormalize, hS, cfc_real_diagonal, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_comm (Real.sqrt (b i)) (f (a i / b i)), mul_assoc, ← pow_two, Real.sq_sqrt (hb i).le,
    mul_comm]

end PetzPerspective
