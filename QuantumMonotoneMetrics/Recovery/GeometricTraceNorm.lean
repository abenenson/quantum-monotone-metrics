/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.Recovery.FaithfulRecovery
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import QuantumInfo.ForMathlib.HermitianMat.Schatten

/-! # Full trace norm controlled by the geometric Fisher quadratic form -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section
namespace FaithfulRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem schatten_one (A : Matrix ι ι ℂ) : schattenNorm A 1 = A.traceNorm := by
  rw [schattenNorm_eq_sum_singularValues_rpow A zero_lt_one, Matrix.traceNorm_eq_sum_singularValues]
  simp

private theorem schatten_two_sq (A : Matrix ι ι ℂ) :
    schattenNorm A 2 ^ 2 = (Aᴴ * A).trace.re := by
  have h := Matrix.isHermitian_mul_conjTranspose_self A.conjTranspose
  have hn : 0 ≤ (Aᴴ * A).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rw [schattenNorm, div_self (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Real.rpow_one]
  rw [← h.cfc_eq, cfc_id' ℝ _ h.isSelfAdjoint, conjTranspose_conjTranspose]
  change ((Aᴴ * A).trace.re ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (Aᴴ * A).trace.re
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn]

private theorem schatten_four_eq_one (S : Matrix ι ι ℂ) (hS : S.IsHermitian)
    (ht : (S ^ 4).trace.re = 1) : schattenNorm S 4 = 1 := by
  let h := Matrix.isHermitian_mul_conjTranspose_self S.conjTranspose
  have hpow : (fun x : ℝ ↦ x ^ ((4 : ℝ) / 2)) = (fun x : ℝ ↦ x ^ (2 : ℕ)) := by
    funext x
    rw [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]
  rw [schattenNorm, hpow, ← h.cfc_eq, cfc_pow_id (R := ℝ) _ 2 h.isSelfAdjoint,
    conjTranspose_conjTranspose, hS.eq]
  have h4 : (S * S) ^ 2 = S ^ 4 := by
    simpa only [pow_two] using (pow_mul S 2 2).symm
  rw [h4]
  change (S ^ 4).trace.re ^ (1 / 4 : ℝ) = 1
  rw [ht, Real.one_rpow]

/-- Schatten Hölder with exponents (4,2,4), specialized to a normalized sandwich. -/
theorem traceNorm_sandwich_sq_le (S Z : Matrix ι ι ℂ) (hS : S.IsHermitian)
    (ht : (S ^ 4).trace.re = 1) :
    (S * Z * S).traceNorm ^ 2 ≤ (Zᴴ * Z).trace.re := by
  have h₁ := schattenNorm_mul_le (S * Z) S (r := 1) (p := 4 / 3) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := schattenNorm_mul_le S Z (r := 4 / 3) (p := 4) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [schatten_one, schatten_four_eq_one S hS ht, mul_one] at h₁
  rw [schatten_four_eq_one S hS ht, one_mul] at h₂
  rw [← schatten_two_sq]
  exact pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) (h₁.trans h₂) 2

/-- The trace norm of a Hermitian matrix is bounded by its geometric Fisher length
at a faithful trace-one reference. -/
theorem traceNorm_sq_le_geometricPairing (σ X : Matrix ι ι ℂ)
    (hσ : σ.PosDef) (hTrace : σ.trace = 1) (hX : X.IsHermitian) :
    X.traceNorm ^ 2 ≤ geometricPairing σ X X := by
  let T := CFC.sqrt σ
  let S := CFC.sqrt T
  let W := weight T
  let Z := W * X * W
  have hT : T.PosDef := (IsStrictlyPositive.sqrt σ hσ.isStrictlyPositive).posDef
  have hS : S.IsHermitian := (CFC.sqrt_nonneg T).posSemidef.isHermitian
  have hS₂ : S * S = T := CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg
  have hSW : S * W = 1 := sqrt_mul_weight hT
  have hWS : W * S = 1 := weight_mul_sqrt hT
  have hW₂ : W * W = weight σ := by
    change S⁻¹ * S⁻¹ = T⁻¹
    rw [← Matrix.mul_inv_rev, hS₂]
  have hSandwich : S * Z * S = X := by
    change S * (W * X * W) * S = X
    calc
      _ = (S * W) * X * (W * S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSW, hWS, Matrix.one_mul, Matrix.mul_one]
  have hS₄ : S ^ 4 = σ := by
    calc
      _ = (S * S) * (S * S) := by simpa only [pow_two] using pow_mul S 2 2
      _ = _ := by rw [hS₂, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
  have hZ : Z.IsHermitian := by
    have hW : W.IsHermitian := weight_hermitian T
    change (W * X * W)ᴴ = W * X * W
    simp only [conjTranspose_mul, hW.eq, hX.eq, Matrix.mul_assoc]
  have hLength : (Zᴴ * Z).trace.re = geometricPairing σ X X := by
    change _ = (X * (weight σ * X * weight σ)).trace.re
    apply congrArg Complex.re
    calc
      _ = (W * (X * (W * W) * X) * W).trace := by
        rw [hZ.eq]
        simp only [Z, Matrix.mul_assoc]
      _ = ((W * W) * (X * (W * W) * X)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by
        rw [hW₂, Matrix.trace_mul_comm (weight σ)]
        simp only [Matrix.mul_assoc]
  have h := traceNorm_sandwich_sq_le S Z hS (by rw [hS₄, hTrace, Complex.one_re])
  rwa [hSandwich, hLength] at h

end FaithfulRecovery
