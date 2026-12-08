/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors, Adam Benenson

The functional-calculus intertwining proof is adapted from
QICLean/Analysis/FunctionalCalculus/CfcConjugation.lean at
ee991bb51549a0c7682eea318acdf455cbe7d992. Its upstream proof credits openai/math
adc7f1241b42e322a6451854ab7e4b4c146bf78a, LogCompression.lean.
This adaptation uses rectangular matrices and Mathlib’s Hermitian
functional calculus. See NOTICE.md for source and attribution.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! # Rectangular compression for positive operator-monotone functions -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace PetzPerspective

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Functional calculus preserves a rectangular intertwining relation. -/
theorem cfc_intertwine {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix m n ℂ)
    (hV : A * V = V * B) (f : ℝ → ℝ) : cfc f A * V = V * cfc f B := by
  let U := hA.eigenvectorUnitary
  let W := hB.eigenvectorUnitary
  let K := star (U : Matrix m m ℂ) * V * (W : Matrix n n ℂ)
  let d := diagonal (fun i => (hA.eigenvalues i : ℂ))
  let e := diagonal (fun i => (hB.eigenvalues i : ℂ))
  have hAu : A = (U : Matrix m m ℂ) * d * star (U : Matrix m m ℂ) := hA.spectral_theorem
  have hBw : B = (W : Matrix n n ℂ) * e * star (W : Matrix n n ℂ) := hB.spectral_theorem
  have huu : star (U : Matrix m m ℂ) * (U : Matrix m m ℂ) = 1 := Unitary.coe_star_mul_self U
  have hww : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self W
  have huU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 := Unitary.coe_mul_star_self U
  have hwW : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self W
  have hdK : d * K = K * e := by
    have h := congrArg (fun T : Matrix m n ℂ => star (U : Matrix m m ℂ) * T * (W : Matrix n n ℂ)) hV
    rw [hAu, hBw] at h
    simpa only [K, Matrix.mul_assoc,
        ← Matrix.mul_assoc (star (U : Matrix m m ℂ)) (U : Matrix m m ℂ), huu,
      Matrix.one_mul, ← Matrix.mul_assoc (star (W : Matrix n n ℂ)) (W : Matrix n n ℂ), hww,
          Matrix.mul_one] using h
  have hdiag : diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * K =
      K * diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) := by
    ext i j
    have h := congrArg (fun T : Matrix m n ℂ => T i j) hdK
    simp only [d, e, Matrix.diagonal_mul, Matrix.mul_diagonal] at h ⊢
    by_cases heq : hA.eigenvalues i = hB.eigenvalues j
    · rw [heq, mul_comm]
    · have hz : K i j = 0 := by
        apply (mul_eq_zero.mp (show ((hA.eigenvalues i : ℂ) - (hB.eigenvalues j : ℂ)) * K i j = 0 by
          linear_combination h)).resolve_left
        simpa only [sub_eq_zero, Complex.ofReal_inj] using heq
      simp only [hz, mul_zero, zero_mul]
  have hk : (U : Matrix m m ℂ) * K * star (W : Matrix n n ℂ) = V := by
    simp only [K, ← Matrix.mul_assoc, huU, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hwW, Matrix.mul_one]
  rw [hA.cfc_eq, hB.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]
  change (U : Matrix m m ℂ) * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (U : Matrix m m ℂ) * V = V * ((W : Matrix n n ℂ) *
    diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * star (W : Matrix n n ℂ))
  rw [← hk]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star (U : Matrix m m ℂ)) (U : Matrix m m ℂ), huu,
    Matrix.one_mul, ← Matrix.mul_assoc (star (W : Matrix n n ℂ)) (W : Matrix n n ℂ), hww]
  simpa only [Matrix.mul_assoc] using congrArg (fun T : Matrix m n ℂ =>
    (U : Matrix m m ℂ) * T * star (W : Matrix n n ℂ)) hdiag

omit [DecidableEq m] [DecidableEq n] in
/-- Order is preserved by rectangular congruence. -/
theorem congr_le_congr {A B : Matrix m m ℂ} (h : A ≤ B) (V : Matrix m n ℂ) :
    Vᴴ * A * V ≤ Vᴴ * B * V := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V

/-- Positive inputs give positive-definite function values. -/
theorem cfc_posDef {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {A : Matrix m m ℂ} (hA : A.PosDef) : (cfc f A).PosDef := by
  rw [hA.isHermitian.cfc_eq]
  change (((hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ (f (hA.isHermitian.eigenvalues i) : ℂ))) *
      star (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ)).PosDef
  have hdiag : (diagonal fun i ↦ (f (hA.isHermitian.eigenvalues i) : ℂ)).PosDef :=
    PosDef.diagonal (fun i ↦ by exact_mod_cast hf _ (hA.eigenvalues_pos i))
  exact hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    (Unitary.isUnit_coe (U := hA.isHermitian.eigenvectorUnitary)))

private theorem congr_cfc_isometry {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix m n ℂ)
    (hV : Vᴴ * V = 1) (hAB : A * V = V * B) (f : ℝ → ℝ) :
    Vᴴ * cfc f A * V = cfc f B := by
  rw [Matrix.mul_assoc, cfc_intertwine hA hB V hAB f, ← Matrix.mul_assoc, hV, Matrix.one_mul]

private theorem exists_compression_majorant {A : Matrix m m ℂ} {D : Matrix n n ℂ}
    (hA : A.IsHermitian) (V : Matrix m n ℂ)
    (hV : Vᴴ * V = 1) (hAD : Vᴴ * A * V ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix m m ℂ, A ≤ B ∧ B * V = V * (D + ε • 1) := by
  let P := V * Vᴴ
  let Q := 1 - P
  have hPstar : Pᴴ = P := by simp [P]
  have hQstar : Qᴴ = Q := by simp [Q, hPstar]
  have hPV : P * V = V := by
    dsimp only [P]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hPP : P * P = P := by
    change P * (V * Vᴴ) = P
    rw [← Matrix.mul_assoc, hPV]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQV : Q * V = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  let C := A + ε⁻¹ • (A * P * A)
  have hC : C.IsHermitian := by
    simp [Matrix.IsHermitian, C, hA.eq, hPstar, mul_assoc]
  let δ := ‖C‖
  have hCδ : C ≤ δ • (1 : Matrix m m ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (IsSelfAdjoint.le_algebraMap_norm_self C hC.isSelfAdjoint)
  let B := V * (D + ε • 1) * Vᴴ + δ • Q
  refine ⟨B, ?_, ?_⟩
  · let Z := P - ε⁻¹ • (P * A * Q)
    have hZstar : Zᴴ = P - ε⁻¹ • (Q * A * P) := by
      simp [Z, hPstar, hQstar, hA.eq, mul_assoc]
    have hPPA : P * (P * A * Q) = P * A * Q := by
      rw [← mul_assoc P (P * A), ← mul_assoc P P A, hPP]
    have hAPP : Q * A * P * P = Q * A * P := by
      rw [mul_assoc (Q * A) P P, hPP]
    have hcross : Q * A * P * (P * A * Q) = Q * A * P * A * Q := by
      rw [← mul_assoc (Q * A * P) (P * A), ← mul_assoc (Q * A * P) P A, hAPP]
    have hZ : ε • (Zᴴ * Z) =
        ε • P - P * A * Q - Q * A * P + ε⁻¹ • (Q * A * P * A * Q) := by
      rw [hZstar]
      dsimp only [Z]
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
        hPP, hPPA, hAPP, hcross, ← mul_assoc ε ε⁻¹ ε⁻¹, mul_inv_cancel₀ hε.ne',
        one_mul, one_smul]
      abel
    have hleft : V * (Vᴴ * A * V) * Vᴴ = P * A * P := by
      simp only [P, Matrix.mul_assoc]
    have hpadding : V * (ε • (1 : Matrix n n ℂ)) * Vᴴ = ε • P := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hbound : Q * (δ • 1 - C) * Q =
        δ • Q - Q * A * Q - ε⁻¹ • (Q * A * P * A * Q) := by
      dsimp only [C]
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
        Matrix.mul_one, hQQ, mul_assoc]
      abel
    have hgap :
        B - A = V * (D - Vᴴ * A * V) * Vᴴ
          + ε • (Zᴴ * Z) + Q * (δ • 1 - C) * Q := by
      rw [hZ, hbound]
      dsimp only [B]
      rw [Matrix.mul_add, Matrix.add_mul, hpadding, Matrix.mul_sub, Matrix.sub_mul, hleft]
      dsimp only [Q]
      noncomm_ring
    rw [Matrix.le_iff, hgap]
    refine PosSemidef.add (PosSemidef.add ?_ ((posSemidef_conjTranspose_mul_self Z).smul hε.le)) ?_
    · simpa only [conjTranspose_conjTranspose] using
        (Matrix.le_iff.mp hAD).conjTranspose_mul_mul_same Vᴴ
    · simpa only [hQstar] using (Matrix.le_iff.mp hCδ).conjTranspose_mul_mul_same Q
  · dsimp only [B]
    simp only [Matrix.add_mul, Matrix.smul_mul, hQV, smul_zero, add_zero, Matrix.mul_assoc,
      hV, Matrix.mul_one]

/-- Operator monotonicity on positive-definite complex matrices of every finite size. -/
def PosOperatorMonotone (f : ℝ → ℝ) : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
    A.PosDef → B.PosDef → A ≤ B → cfc f A ≤ cfc f B

private theorem scalar_monotone {f : ℝ → ℝ} (hf : PosOperatorMonotone f) :
    MonotoneOn f (Set.Ioi 0) := by
  intro x hx y hy hxy
  let I : Matrix (Fin 1) (Fin 1) ℂ := 1
  have h := hf (PosDef.one.smul hx : (x • I).PosDef) (PosDef.one.smul hy : (y • I).PosDef)
    (smul_le_smul_of_nonneg_right hxy PosSemidef.one.nonneg)
  have hcalc (z : ℝ) : cfc f (z • I) = f z • I := by
    simpa only [I, Algebra.algebraMap_eq_smul_one] using
      (cfc_algebraMap (A := Matrix (Fin 1) (Fin 1) ℂ) z f)
  rw [hcalc, hcalc] at h
  have hd := (Matrix.le_iff.mp h).diag_nonneg (i := (0 : Fin 1))
  simpa [I, Complex.real_smul] using (Complex.le_def.mp hd).1

private theorem scalar_shift_tendsto {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {x : ℝ} (hx : 0 < x) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ f (x + ε k)) atTop (𝓝 (f x)) := by
  have hupper : Tendsto (fun k ↦ (x + ε k) * f (1 / x)) atTop (𝓝 (f x)) := by
    have hconst : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [add_zero, ← hsymm x hx] using
      (hconst.add hlim).mul (tendsto_const_nhds (x := f (1 / x)))
  refine tendsto_const_nhds.squeeze hupper (fun k ↦ ?_) (fun k ↦ ?_)
  · exact scalar_monotone hf hx (add_pos_of_pos_of_nonneg hx (hε k)) (le_add_of_nonneg_right (hε k))
  · have hpos := add_pos_of_pos_of_nonneg hx (hε k)
    rw [hsymm _ hpos]
    exact mul_le_mul_of_nonneg_left
      (scalar_monotone hf (one_div_pos.mpr hpos) (one_div_pos.mpr hx)
        (one_div_le_one_div_of_le hx (le_add_of_nonneg_right (hε k)))) hpos.le

private theorem cfc_shift_tendsto {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {D : Matrix n n ℂ} (hD : D.PosDef) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ cfc f (D + ε k • 1)) atTop (𝓝 (cfc f D)) := by
  let U : Matrix n n ℂ := hD.isHermitian.eigenvectorUnitary
  have hshift (r : ℝ) : cfc f (D + r • 1) = cfc (fun x ↦ f (x + r)) D := by
    let g : ℝ → ℝ := fun x ↦ x + r
    have hg : cfc g D = D + r • 1 := by
      exact (cfc_add_const r (fun x : ℝ ↦ x) D continuous_id.continuousOn
        hD.isHermitian.isSelfAdjoint).trans (by
          rw [cfc_id' ℝ D hD.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one])
    rw [← hg]
    exact (cfc_comp' f g D ((D.finite_real_spectrum.image g).continuousOn f)
      (D.finite_real_spectrum.continuousOn g) hD.isHermitian.isSelfAdjoint).symm
  have hform (g : ℝ → ℝ) :
      cfc g D = U * diagonal (fun i ↦ (g (hD.isHermitian.eigenvalues i) : ℂ)) * star U := by
    rw [hD.isHermitian.cfc_eq]
    rfl
  simp_rw [hshift, hform]
  let diagLM : (n → ℂ) →ₗ[ℂ] Matrix n n ℂ := diagonalLinearMap n ℂ ℂ
  have hdiag :
      Tendsto (fun k ↦ diagonal (fun i ↦ (f (hD.isHermitian.eigenvalues i + ε k) : ℂ)))
        atTop (𝓝 (diagonal (fun i ↦ (f (hD.isHermitian.eigenvalues i) : ℂ)))) :=
    (diagLM.continuous_of_finiteDimensional.tendsto _).comp <|
      tendsto_pi_nhds.mpr fun i ↦ (Complex.continuous_ofReal.tendsto _).comp
        (scalar_shift_tendsto hf hsymm (hD.eigenvalues_pos i) hε hlim)
  exact ((continuous_mul_const (star U)).comp (continuous_const_mul U)).tendsto _ |>.comp hdiag

private def stackRows {p : Type} (X : Matrix m p ℂ) (Y : Matrix n p ℂ) :
    Matrix (m ⊕ n) p ℂ :=
  Matrix.of (Sum.elim X Y)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
@[simp] private theorem stackRows_inl {p : Type} (X : Matrix m p ℂ) (Y : Matrix n p ℂ)
    (i : m) (j : p) : stackRows X Y (Sum.inl i) j = X i j := rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
@[simp] private theorem stackRows_inr {p : Type} (X : Matrix m p ℂ) (Y : Matrix n p ℂ)
    (i : n) (j : p) : stackRows X Y (Sum.inr i) j = Y i j := rfl

omit [DecidableEq m] [DecidableEq n] in
private theorem stackRows_gram (X : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    (stackRows X Y)ᴴ * stackRows X Y = Xᴴ * X + Yᴴ * Y := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq m] [DecidableEq n] in
private theorem stackRows_block_congr (X : Matrix m n ℂ) (Y : Matrix n n ℂ)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (stackRows X Y)ᴴ * fromBlocks A 0 0 B * stackRows X Y =
      Xᴴ * A * X + Yᴴ * B * Y := by
  have hact : fromBlocks A 0 0 B * stackRows X Y = stackRows (A * X) (B * Y) := by
    ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [Matrix.mul_assoc, hact, Matrix.mul_assoc Xᴴ, Matrix.mul_assoc Yᴴ]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private theorem cfc_blockDiag {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let E : Matrix (m ⊕ n) m ℂ := stackRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ)
  let F : Matrix (m ⊕ n) n ℂ := stackRows (0 : Matrix m n ℂ) 1
  have hblk : (fromBlocks A 0 0 B).IsHermitian := by
    simp [Matrix.IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  have hE₁ (Z : Matrix (m ⊕ n) (m ⊕ n) ℂ) (i : m ⊕ n) (j : m) :
      (Z * E) i j = Z i (Sum.inl j) := by
    simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hE₂ (Z : Matrix m m ℂ) : E * Z = stackRows Z (0 : Matrix n m ℂ) := by
    ext (i | i) j <;> simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hF₁ (Z : Matrix (m ⊕ n) (m ⊕ n) ℂ) (i : m ⊕ n) (j : n) :
      (Z * F) i j = Z i (Sum.inr j) := by
    simp [F, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hF₂ (Z : Matrix n n ℂ) : F * Z = stackRows (0 : Matrix m n ℂ) Z := by
    ext (i | i) j <;> simp [F, Matrix.mul_apply, Matrix.one_apply]
  have hE : fromBlocks A 0 0 B * E = E * A := by
    ext (i | i) j <;> simp [hE₁, hE₂]
  have hF : fromBlocks A 0 0 B * F = F * B := by
    ext (i | i) j <;> simp [hF₁, hF₂]
  ext i (j | j)
  · have h := congrArg (fun Z : Matrix (m ⊕ n) m ℂ ↦ Z i j)
      (cfc_intertwine hblk hA E hE f)
    cases i <;> simpa [hE₁, hE₂] using h
  · have h := congrArg (fun Z : Matrix (m ⊕ n) n ℂ ↦ Z i j)
      (cfc_intertwine hblk hB F hF f)
    cases i <;> simpa [hF₁, hF₂] using h

/-- Rectangular compression at positive-definite operands from operator monotonicity. -/
theorem contraction_jensen {f : ℝ → ℝ} (hf : PosOperatorMonotone f)
    (hfpos : ∀ t > 0, 0 < f t) (hsymm : ∀ t > 0, f t = t * f (1 / t))
    {A : Matrix m m ℂ} {D : Matrix n n ℂ} (hA : A.PosDef) (hD : D.PosDef)
    (X : Matrix m n ℂ) (hX : Xᴴ * X ≤ 1) (hXD : Xᴴ * A * X ≤ D) :
    Xᴴ * cfc f A * X ≤ cfc f D := by
  let S : Matrix n n ℂ := CFC.sqrt (1 - Xᴴ * X)
  have hS : Sᴴ * S = 1 - Xᴴ * X := by
    rw [show Sᴴ = S from (CFC.sqrt_nonneg _).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.le_iff.mp hX).nonneg
  let V := stackRows X S
  have hV : Vᴴ * V = 1 := by rw [stackRows_gram, hS]; abel
  let A₀ : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks A 0 0 0
  have hA₀ : A₀.PosSemidef := by
    let := hA.isUnit.invertible
    simpa only [A₀, conjTranspose_zero] using
      (PosDef.fromBlocks₁₁ (0 : Matrix m n ℂ) (0 : Matrix n n ℂ) hA).2
        (by simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] using
          (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef))
  have hVA₀ : Vᴴ * A₀ * V ≤ D := by
    simpa only [V, A₀, stackRows_block_congr, Matrix.mul_zero, Matrix.zero_mul, add_zero] using hXD
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hlim : Tendsto (fun k ↦ ε k + ε k) atTop (𝓝 0) := by
    have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_add] using hεlim.add hεlim
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (cfc_shift_tendsto hf hsymm hD (fun k ↦ add_nonneg (hε k).le (hε k).le) hlim) ?_
  intro k
  let r := ε k
  have hr : 0 < r := hε k
  let Aε := A₀ + r • 1
  have hAε : Aε.PosDef := by
    dsimp only [Aε]
    rw [add_comm]
    exact (PosDef.one.smul hr).add_posSemidef hA₀
  have hblock : Aε = fromBlocks (A + r • 1) 0 0 (r • 1) := by
    ext (i | i) (j | j) <;>
      simp [Aε, A₀, Matrix.one_apply, Matrix.smul_apply, smul_ite]
  have hDε : (D + r • 1).PosDef := hD.add_posSemidef (PosSemidef.one.smul hr.le)
  have hDε₂ : (D + r • 1 + r • 1).PosDef :=
    hDε.add_posSemidef (PosSemidef.one.smul hr.le)
  have hVAε : Vᴴ * Aε * V ≤ D + r • 1 := by
    dsimp only [Aε]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    exact add_le_add hVA₀ le_rfl
  obtain ⟨B, hAB, hBV⟩ := exists_compression_majorant hAε.isHermitian V hV hVAε hr
  have hB : B.PosDef := by
    rw [← add_sub_cancel Aε B]
    exact hAε.add_posSemidef (Matrix.le_iff.mp hAB)
  have h := congr_le_congr (hf hAε hB hAB) V
  rw [congr_cfc_isometry hB.isHermitian hDε₂.isHermitian V hV hBV f, hblock,
    cfc_blockDiag (hA.add_posSemidef (PosSemidef.one.smul hr.le)).isHermitian
      (PosDef.one.smul hr).isHermitian, stackRows_block_congr] at h
  have hmono := congr_le_congr
    (hf hA (hA.add_posSemidef (PosSemidef.one.smul hr.le))
      (le_add_of_nonneg_right (PosSemidef.one.smul hr.le).nonneg)) X
  have hpos := ((cfc_posDef hfpos (PosDef.one.smul hr)).posSemidef.conjTranspose_mul_mul_same S).nonneg
  simpa only [add_smul, ← add_assoc] using hmono.trans ((le_add_of_nonneg_right hpos).trans h)

end PetzPerspective
