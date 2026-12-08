/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Analysis.Matrix.Order
import QuantumInfo.Channels.Bundled

/-! # Preparing a state from a scalar reservoir -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace PetzReservoir

variable {β : Type} [Fintype β]

private def reservoirFactor (τ : Matrix β β ℂ) : Matrix β β ℂ := by
  classical
  exact CFC.sqrt τ

private theorem sqrt_mul_conjTranspose (τ : Matrix β β ℂ) (hτ : τ.PosSemidef) :
    reservoirFactor τ * (reservoirFactor τ)ᴴ = τ := by
  classical
  unfold reservoirFactor
  rw [(CFC.sqrt_nonneg τ).posSemidef.isHermitian.eq, ← pow_two, CFC.sq_sqrt τ hτ.nonneg]

variable [DecidableEq β]

private def keep : Matrix β (β ⊕ Unit) ℂ :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ (1 : Matrix β β ℂ) i j) (fun _ ↦ 0)

private def prepare (R : Matrix β β ℂ) (k : β) : Matrix β (β ⊕ Unit) ℂ :=
  Matrix.of fun i ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ R i k)

private def kraus (R : Matrix β β ℂ) : Option β → Matrix β (β ⊕ Unit) ℂ
  | none => keep
  | some k => prepare R k

private theorem keep_congr (X : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) :
    keep (β := β) * X * (keep (β := β))ᴴ = X.submatrix Sum.inl Sum.inl := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, keep, Matrix.one_apply]

omit [DecidableEq β] in
private theorem prepare_congr (R : Matrix β β ℂ) (k : β)
    (X : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) (i j : β) :
    (prepare R k * X * (prepare R k)ᴴ) i j = X (.inr ()) (.inr ()) * (R i k * star (R j k)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, prepare, mul_left_comm, mul_assoc]

private theorem kraus_apply (R : Matrix β β ℂ) (X : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) :
    MatrixMap.of_kraus (kraus R) (kraus R) X =
      X.submatrix Sum.inl Sum.inl + X (.inr ()) (.inr ()) • (R * Rᴴ) := by
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  ext i j
  simp only [Fintype.sum_option, Matrix.add_apply, Matrix.sum_apply, kraus, keep_congr,
    prepare_congr]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]

/-- Retain the input's first block and send the scalar reservoir to a prescribed state. -/
def channel (τ : Matrix β β ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1) :
    CPTPMap (β ⊕ Unit) β ℂ where
  toLinearMap := MatrixMap.of_kraus (kraus (reservoirFactor τ)) (kraus (reservoirFactor τ))
  cp := MatrixMap.of_kraus_isCompletelyPositive _
  TP := by
    intro X
    rw [kraus_apply, sqrt_mul_conjTranspose τ hτ, Matrix.trace_add, Matrix.trace_smul,
      ht, smul_eq_mul, mul_one]
    simp [Matrix.trace, Fintype.sum_sum_type]

/-- The first block survives entrywise, including coherences between its coordinates. -/
theorem channel_apply (τ : Matrix β β ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (X : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) :
    (channel τ hτ ht).map X = X.submatrix Sum.inl Sum.inl + X (.inr ()) (.inr ()) • τ := by
  change MatrixMap.of_kraus (kraus (reservoirFactor τ)) (kraus (reservoirFactor τ)) X = _
  rw [kraus_apply, sqrt_mul_conjTranspose τ hτ]

/-- Block-diagonally append a single scalar. -/
def appendScalar (X : Matrix β β ℂ) (t : ℂ) : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ :=
  Matrix.fromBlocks X 0 0 (Matrix.of fun _ _ ↦ t)

/-- Closed form on a matrix with no coherences involving the reservoir. -/
theorem channel_apply_appendScalar (τ : Matrix β β ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (X : Matrix β β ℂ) (t : ℂ) : (channel τ hτ ht).map (appendScalar X t) = X + t • τ := by
  rw [channel_apply]
  rfl

omit [DecidableEq β] in
/-- A nonzero positive semidefinite matrix has strictly positive trace. -/
theorem trace_pos {D : Matrix β β ℂ} (hD : D.PosSemidef) (hne : D ≠ 0) : 0 < D.trace := by
  classical
  have ht : D.trace ≠ 0 := by
    intro hz
    have hz' : (reservoirFactor D * (reservoirFactor D)ᴴ).trace = 0 :=
      (congrArg Matrix.trace (sqrt_mul_conjTranspose D hD)).trans hz
    have h := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz'
    apply hne
    rw [← sqrt_mul_conjTranspose D hD, h, zero_mul]
  exact lt_of_le_of_ne hD.trace_nonneg (Ne.symm ht)

omit [Fintype β] [DecidableEq β] in
/-- Block-diagonal attachment of a positive scalar preserves positive definiteness. -/
theorem appendScalar_posDef [Finite β] {X : Matrix β β ℂ} (hX : X.PosDef)
    {t : ℝ} (ht : 0 < t) : (appendScalar X (t : ℂ)).PosDef := by
  let := Fintype.ofFinite β
  let S : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (t : ℂ)
  have hS : S.PosDef := by
    have h_eq : S = Matrix.diagonal (fun _ : Unit ↦ (t : ℂ)) := by
      ext i j
      cases i
      cases j
      simp [S]
    rw [h_eq]
    exact Matrix.PosDef.diagonal (fun _ ↦ Complex.zero_lt_real.mpr ht)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hX.isHermitian (by simp) hS.isHermitian) fun x hx ↦ ?_
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have split : star x ⬝ᵥ (appendScalar X (t : ℂ) *ᵥ x) =
      star u ⬝ᵥ (X *ᵥ u) + star v ⬝ᵥ (S *ᵥ v) := by
    simp [appendScalar, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, u, v, S]
  rw [split]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hx
      funext j
      cases j with
      | inl i => exact congrFun hu i
      | inr i => exact congrFun hv i
    exact add_pos_of_nonneg_of_pos (hX.posSemidef.dotProduct_mulVec_nonneg _)
      (hS.dotProduct_mulVec_pos hv)
  · exact add_pos_of_pos_of_nonneg (hX.dotProduct_mulVec_pos hu)
      (hS.posSemidef.dotProduct_mulVec_nonneg _)

omit [Fintype β] [DecidableEq β] in
/-- Appending a zero scalar preserves positive semidefiniteness. -/
theorem appendScalar_zero_posSemidef [Finite β] {X : Matrix β β ℂ} (hX : X.PosSemidef) :
    (appendScalar X 0).PosSemidef := by
  let := Fintype.ofFinite β
  have hzero : (Matrix.of (fun _ _ : Unit ↦ (0 : ℂ))) = 0 := rfl
  have hHerm : (appendScalar X 0).IsHermitian := by
    unfold appendScalar
    rw [hzero]
    exact Matrix.IsHermitian.fromBlocks hX.isHermitian (by simp) Matrix.isHermitian_zero
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  simpa [appendScalar, hzero, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    Function.comp_apply] using hX.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

omit [DecidableEq β] in
/-- Appending a scalar adds that scalar to the trace. -/
theorem trace_appendScalar (X : Matrix β β ℂ) (t : ℂ) :
    (appendScalar X t).trace = X.trace + t := by
  simp [appendScalar, Matrix.trace, Fintype.sum_sum_type]

omit [Fintype β] [DecidableEq β] in
/-- Appending a real scalar preserves Hermiticity. -/
theorem appendScalar_isHermitian {X : Matrix β β ℂ} (hX : X.IsHermitian) (t : ℝ) :
    (appendScalar X (t : ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.fromBlocks hX (by simp) ?_
  apply Matrix.IsHermitian.ext
  intro i j
  simp

/-- A positive nonzero gap is added to a retained state by a CPTP channel.
A retained tangent with zero reservoir component is sent to the original tangent. -/
theorem exists_channel_of_gap (X T D : Matrix β β ℂ) (hD : D.PosSemidef) (hne : D ≠ 0) :
    ∃ Φ : CPTPMap (β ⊕ Unit) β ℂ,
      Φ.map (appendScalar X D.trace) = X + D ∧ Φ.map (appendScalar T 0) = T := by
  have htrace : 0 < D.trace := trace_pos hD hne
  let t := D.trace.re
  have ht : 0 < t := (Complex.lt_def.mp htrace).1
  have hre : (t : ℂ) = D.trace := (Complex.eq_re_of_ofReal_le htrace.le).symm
  let τ : Matrix β β ℂ := t⁻¹ • D
  have hτ : τ.PosSemidef := hD.smul (inv_nonneg.mpr ht.le)
  have hτ' : τ = (D.trace⁻¹ : ℂ) • D := by
    rw [← hre]
    ext i j
    simp [τ, Matrix.smul_apply, Complex.real_smul]
  have hτt : τ.trace = 1 := by
    rw [hτ', Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrace.ne']
  refine ⟨channel τ hτ hτt, ?_, ?_⟩
  · rw [channel_apply_appendScalar, hτ', smul_smul, mul_inv_cancel₀ htrace.ne', one_smul]
  · rw [channel_apply_appendScalar, zero_smul, add_zero]

/-- For a strict nonzero Loewner gap, adding the reservoir to an anchored state
allows the bundled channel to add the gap to the system alone. -/
theorem exists_anchored_channel {A B : Matrix β β ℂ} (h : A ≤ B) (hne : A ≠ B)
    (T : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) :
    ∃ Φ : CPTPMap ((β ⊕ Unit) ⊕ Unit) (β ⊕ Unit) ℂ,
      Φ.map (appendScalar (appendScalar A 1) (B - A).trace) = appendScalar B 1 ∧
      Φ.map (appendScalar T 0) = T := by
  have hgap : (B - A).PosSemidef := Matrix.le_iff.mp h
  have hgap_ne : B - A ≠ 0 := fun hz ↦ hne (sub_eq_zero.mp hz).symm
  have himage_ne : appendScalar (B - A) 0 ≠ 0 := by
    intro hz
    apply hgap_ne
    exact congrArg (fun X : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ ↦ X.submatrix Sum.inl Sum.inl) hz
  obtain ⟨Φ, hΦ, hT⟩ := exists_channel_of_gap (appendScalar A 1) T (appendScalar (B - A) 0)
    (appendScalar_zero_posSemidef hgap) himage_ne
  rw [trace_appendScalar, add_zero] at hΦ
  have hadd : appendScalar A 1 + appendScalar (B - A) 0 = appendScalar B 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (A + (B - A)) i j = B i j
        rw [add_comm A, sub_add_cancel]
      | inr j => simp [appendScalar]
    | inr i => cases j <;> simp [appendScalar]
  exact ⟨Φ, hΦ.trans hadd, hT⟩

omit [DecidableEq β] in
/-- The input state in `exists_anchored_channel` is faithful. -/
theorem anchored_reservoir_posDef {A B : Matrix β β ℂ} (hA : A.PosDef)
    (h : A ≤ B) (hne : A ≠ B) : (appendScalar (appendScalar A 1) (B - A).trace).PosDef := by
  classical
  have hgap : 0 < (B - A).trace := trace_pos (Matrix.le_iff.mp h)
    (fun hz ↦ hne (sub_eq_zero.mp hz).symm)
  have hreal : (B - A).trace = ((B - A).trace.re : ℂ) := Complex.eq_re_of_ofReal_le hgap.le
  rw [hreal]
  have hAnchor : (appendScalar A 1).PosDef := appendScalar_posDef hA zero_lt_one
  exact appendScalar_posDef hAnchor (Complex.lt_def.mp hgap).1

omit [DecidableEq β] in
/-- The input and output in `exists_anchored_channel` have the same trace. -/
theorem anchored_reservoir_trace (A B : Matrix β β ℂ) :
    (appendScalar (appendScalar A 1) (B - A).trace).trace = (appendScalar B 1).trace := by
  simp only [trace_appendScalar, Matrix.trace_sub]
  abel

omit [Fintype β] [DecidableEq β] in
private theorem posDef_inv_smul {X : Matrix β β ℂ} (hX : X.PosDef) {t : ℂ}
    (ht : 0 < t) : (t⁻¹ • X).PosDef := by
  let r := t.re
  have hr : 0 < r := (Complex.lt_def.mp ht).1
  have hr' : t = (r : ℂ) := Complex.eq_re_of_ofReal_le ht.le
  have hs : t⁻¹ • X = r⁻¹ • X := by
    rw [hr']
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [hs]
  exact hX.smul (inv_pos.mpr hr)

/-- The scalar reservoir produces faithful normalized states with the same scaling
on both sides, and the channel preserves the scaled system-anchor tangent. -/
theorem normalized_anchored_channel {A B : Matrix β β ℂ} (hA : A.PosDef)
    (h : A ≤ B) (hne : A ≠ B) (T : Matrix (β ⊕ Unit) (β ⊕ Unit) ℂ) :
    let s := (B.trace + 1)⁻¹
    let X := s • appendScalar (appendScalar A 1) (B - A).trace
    let Y := s • appendScalar B 1
    (X.PosDef ∧ X.trace = 1) ∧ (Y.PosDef ∧ Y.trace = 1) ∧
      ∃ Φ : CPTPMap ((β ⊕ Unit) ⊕ Unit) (β ⊕ Unit) ℂ,
        Φ.map X = Y ∧ Φ.map (s • appendScalar T 0) = s • T := by
  dsimp only
  have hB : B.PosDef := by
    have hp := hA.add_posSemidef (Matrix.le_iff.mp h)
    rwa [add_comm A, sub_add_cancel] at hp
  have hY : (appendScalar B 1).PosDef := appendScalar_posDef hB zero_lt_one
  have ht : 0 < B.trace + 1 := by
    rw [← trace_appendScalar B 1]
    exact hY.trace_pos
  have htrace : (appendScalar (appendScalar A 1) (B - A).trace).trace = B.trace + 1 :=
    (anchored_reservoir_trace A B).trans (trace_appendScalar B 1)
  refine ⟨⟨posDef_inv_smul (anchored_reservoir_posDef hA h hne) ht, ?_⟩,
    ⟨posDef_inv_smul hY ht, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, htrace, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · rw [Matrix.trace_smul, trace_appendScalar, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · obtain ⟨Φ, hΦ, hT⟩ := exists_anchored_channel h hne T
    exact ⟨Φ, by rw [map_smul, hΦ], by rw [map_smul, hT]⟩

end PetzReservoir
