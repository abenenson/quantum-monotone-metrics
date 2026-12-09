/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumInfo.Channels.Dual
import Mathlib.Analysis.Matrix.Order

/-! # The Petz recovery channel at a faithful reference

The reference and its channel image may have different dimensions. The bilinear trace
pairing specializes on Hermitian tangents to the Fisher metric for the geometric
response. See Gao, Li, Marvian and Rouzé, Theorem 4.10 (arXiv:2302.02341v1).
-/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace FaithfulRecovery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Inverse square root of a reference. -/
def weight (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ := (CFC.sqrt σ)⁻¹

private theorem sqrt_hermitian (σ : Matrix ι ι ℂ) : (CFC.sqrt σ).IsHermitian :=
  (CFC.sqrt_nonneg σ).posSemidef.isHermitian

/-- The inverse square root is Hermitian. -/
theorem weight_hermitian (σ : Matrix ι ι ℂ) : (weight σ).IsHermitian :=
  (sqrt_hermitian σ).inv

/-- Faithfulness makes the inverse square root a left inverse. -/
theorem weight_mul_sqrt {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    weight σ * CFC.sqrt σ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff σ hσ.posSemidef.nonneg).mpr hσ.isUnit))

/-- Faithfulness makes the inverse square root a right inverse. -/
theorem sqrt_mul_weight {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    CFC.sqrt σ * weight σ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff σ hσ.posSemidef.nonneg).mpr hσ.isUnit))

/-- Conjugation by the inverse square root sends a faithful reference to the identity. -/
theorem weight_sandwich_self {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    weight σ * σ * weight σ = 1 := by
  calc
    _ = weight σ * (CFC.sqrt σ * CFC.sqrt σ) * weight σ := by
      rw [CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
    _ = (weight σ * CFC.sqrt σ) * (CFC.sqrt σ * weight σ) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [weight_mul_sqrt hσ, sqrt_mul_weight hσ, Matrix.one_mul]

/-- The matrix map underlying the Petz channel at σ. -/
def recoveryMap (Φ : CPTPMap ι κ ℂ) (σ : Matrix ι ι ℂ) : MatrixMap κ ι ℂ :=
  MatrixMap.conj (CFC.sqrt σ) ∘ₗ Φ.map.dual ∘ₗ MatrixMap.conj (weight (Φ.map σ))

/-- Evaluate the Petz map as two conjugations around the channel trace dual. -/
theorem recoveryMap_apply (Φ : CPTPMap ι κ ℂ) (σ : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    recoveryMap Φ σ Y = CFC.sqrt σ *
      Φ.map.dual (weight (Φ.map σ) * Y * weight (Φ.map σ)) * CFC.sqrt σ := by
  change CFC.sqrt σ * Φ.map.dual
      (weight (Φ.map σ) * Y * (weight (Φ.map σ))ᴴ) * (CFC.sqrt σ)ᴴ = _
  rw [(sqrt_hermitian σ).eq, (weight_hermitian (Φ.map σ)).eq]

omit [DecidableEq ι] in
private theorem trace_sandwich (S Z : Matrix ι ι ℂ) :
    (S * Z * S).trace = ((S * S) * Z).trace := Matrix.trace_mul_cycle S Z S

/-- Faithfulness at both references gives trace preservation. -/
theorem recoveryMap_trace_preserving (Φ : CPTPMap ι κ ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hτ : (Φ.map σ).PosDef) : (recoveryMap Φ σ).IsTracePreserving := by
  intro Y
  let τ := Φ.map σ
  let W := weight τ
  calc
    _ = (σ * Φ.map.dual (W * Y * W)).trace := by
      rw [recoveryMap_apply, trace_sandwich, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
    _ = (τ * (W * Y * W)).trace := (MatrixMap.Dual.trace_eq Φ.map σ _).symm
    _ = ((W * τ * W) * Y).trace := by
      calc
        _ = (τ * W * Y * W).trace := by simp only [Matrix.mul_assoc]
        _ = ((W * τ * W) * Y).trace := by
          rw [Matrix.trace_mul_cycle (τ * W) Y W]
          simp only [Matrix.mul_assoc]
    _ = Y.trace := by rw [show W * τ * W = 1 from weight_sandwich_self hτ, one_mul]

/-- The unrotated Petz recovery channel. -/
def recoveryChannel (Φ : CPTPMap ι κ ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hτ : (Φ.map σ).PosDef) : CPTPMap κ ι ℂ where
  toLinearMap := recoveryMap Φ σ
  cp := ((MatrixMap.conj_isCompletelyPositive (weight (Φ.map σ))).comp Φ.cp.dual).comp
    (MatrixMap.conj_isCompletelyPositive (CFC.sqrt σ))
  TP := recoveryMap_trace_preserving Φ hσ hτ

/-- The unrotated Petz channel recovers the reference state exactly. -/
theorem recoveryChannel_reference (Φ : CPTPMap ι κ ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hτ : (Φ.map σ).PosDef) :
    (recoveryChannel Φ hσ hτ).map (Φ.map σ) = σ := by
  change recoveryMap Φ σ (Φ.map σ) = σ
  rw [recoveryMap_apply, weight_sandwich_self hτ, (show Φ.map.dual 1 = 1 from Φ.TP.dual),
    mul_one, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]

/-- Real bilinear geometric-response pairing on Hermitian matrices, extended to all matrices. -/
def geometricPairing (σ X Y : Matrix ι ι ℂ) : ℝ :=
  (X * (weight σ * Y * weight σ)).trace.re

/-- The Petz channel is the adjoint for the geometric-response pairing. -/
theorem geometricPairing_adjoint (Φ : CPTPMap ι κ ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hτ : (Φ.map σ).PosDef) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    geometricPairing σ X ((recoveryChannel Φ hσ hτ).map Y) =
      geometricPairing (Φ.map σ) (Φ.map X) Y := by
  let W := weight σ
  let S := CFC.sqrt σ
  let V := weight (Φ.map σ) * Y * weight (Φ.map σ)
  change (X * (W * (recoveryMap Φ σ Y) * W)).trace.re = (Φ.map X * V).trace.re
  rw [recoveryMap_apply]
  change (X * (W * (S * Φ.map.dual V * S) * W)).trace.re = _
  have h : W * (S * Φ.map.dual V * S) * W = Φ.map.dual V := by
    calc
      _ = (W * S) * Φ.map.dual V * (S * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show W * S = 1 from weight_mul_sqrt hσ,
        show S * W = 1 from sqrt_mul_weight hσ, Matrix.one_mul, Matrix.mul_one]
  rw [h, ← MatrixMap.Dual.trace_eq Φ.map X V]

/-- The geometric trace pairing is symmetric. -/
theorem geometricPairing_comm (σ X Y : Matrix ι ι ℂ) :
    geometricPairing σ X Y = geometricPairing σ Y X := by
  unfold geometricPairing
  have heq : (X * (weight σ * Y * weight σ)).trace =
      ((X * weight σ) * (Y * weight σ)).trace := by simp only [Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_comm (X * weight σ) (Y * weight σ)]
  simp only [Matrix.mul_assoc]

/-- The metric deficit bounds the recovery error whenever the reverse channel contracts
the geometric-response quadratic form on the image tangent. -/
theorem recovery_defect_of_contraction (Φ : CPTPMap ι κ ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hτ : (Φ.map σ).PosDef) (X : Matrix ι ι ℂ)
    (h : let Y := Φ.map X
         let Z := (recoveryChannel Φ hσ hτ).map Y
         geometricPairing σ Z Z ≤ geometricPairing (Φ.map σ) Y Y) :
    let Y := Φ.map X
    let Z := (recoveryChannel Φ hσ hτ).map Y
    geometricPairing σ (X - Z) (X - Z) ≤
      geometricPairing σ X X - geometricPairing (Φ.map σ) Y Y := by
  let Y := Φ.map X
  let Z := (recoveryChannel Φ hσ hτ).map Y
  change geometricPairing σ Z Z ≤ geometricPairing (Φ.map σ) Y Y at h
  change geometricPairing σ (X - Z) (X - Z) ≤ _
  have hAdj : geometricPairing σ X Z = geometricPairing (Φ.map σ) Y Y :=
    geometricPairing_adjoint Φ hσ hτ X Y
  have hExpand : geometricPairing σ (X - Z) (X - Z) =
      geometricPairing σ X X - geometricPairing σ Z X -
        (geometricPairing σ X Z - geometricPairing σ Z Z) := by
    simp only [geometricPairing, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hExpand, geometricPairing_comm σ Z X, hAdj]
  linarith

end FaithfulRecovery
