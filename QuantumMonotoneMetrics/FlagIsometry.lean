/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.StateMetric
import QuantumMonotoneMetrics.FlagErasure

/-!
# Inserting and erasing an independent faithful flag

Insert a fixed faithful finite ancilla by tensor product and erase it by the bundled
partial trace. Erasure recovers the original state and every traceless Hermitian tangent.
Applying metric contraction in both directions preserves squared tangent length.

## Main results

* `prepare` is the bundled channel inserting a faithful ancilla as the left factor.
* `erase_prepare` is the matrix left-inverse identity.
* `metric_flag_sq` proves invariance of squared tangent length under flag insertion.
-/

open scoped Kronecker MatrixOrder ComplexOrder

noncomputable section

namespace PetzFlagIsometry

open QuantumMonotoneMetrics

section Channels

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private def prepareRight (τ : FaithfulDensity β) : CPTPMap α (α × β) ℂ where
  toLinearMap := (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip τ.val
  cp := MatrixMap.kron_kronecker_const τ.property.1.posSemidef
  TP X := by
    change (X ⊗ₖ τ.val).trace = X.trace
    rw [Matrix.trace_kronecker, τ.property.2, mul_one]

/-- Insert a fixed faithful ancilla as the first tensor factor. -/
def prepare (τ : FaithfulDensity β) : CPTPMap α (β × α) ℂ :=
  CPTPMap.SWAP ∘ₘ prepareRight τ

/-- The prepared matrix is the Kronecker product of the ancilla and the input. -/
theorem prepare_apply (τ : FaithfulDensity β) (X : Mat α) :
    (prepare τ).map X = τ.val ⊗ₖ X := by
  ext ⟨b, i⟩ ⟨c, j⟩
  change X i j * τ.val b c = τ.val b c * X i j
  exact mul_comm _ _

/-- Preparation maps a faithful state to a faithful state. -/
theorem prepare_posDef (τ : FaithfulDensity β) (ρ : FaithfulDensity α) :
    ((prepare τ).map ρ.val).PosDef := by
  rw [prepare_apply]
  exact τ.property.1.kronecker ρ.property.1

/-- Erasing the prepared ancilla recovers the entire input matrix. -/
theorem erase_prepare (τ : FaithfulDensity β) (X : Mat α) :
    (CPTPMap.traceLeft (d₁ := β) (d₂ := α)).map ((prepare τ).map X) = X := by
  rw [prepare_apply]
  ext i j
  change (∑ b : β, τ.val b b * X i j) = X i j
  rw [← Finset.sum_mul]
  change τ.val.trace * X i j = X i j
  rw [τ.property.2, one_mul]

/-- The prepared state has faithful output upon erasing the ancilla. -/
theorem erase_prepare_posDef (τ : FaithfulDensity β) (ρ : FaithfulDensity α) :
    ((CPTPMap.traceLeft (d₁ := β) (d₂ := α)).map
      (mapFaithful (prepare τ) ρ (prepare_posDef τ ρ)).val).PosDef := by
  change ((CPTPMap.traceLeft (d₁ := β) (d₂ := α)).map ((prepare τ).map ρ.val)).PosDef
  rw [erase_prepare]
  exact ρ.property.1

/-- The typed partial trace of the prepared faithful state is the original state. -/
theorem erase_prepare_state (τ : FaithfulDensity β) (ρ : FaithfulDensity α) :
    mapFaithful CPTPMap.traceLeft (mapFaithful (prepare τ) ρ (prepare_posDef τ ρ))
      (erase_prepare_posDef τ ρ) = ρ :=
  Subtype.ext (erase_prepare τ ρ.val)

/-- The typed partial trace of the prepared tangent is the original tangent. -/
theorem erase_prepare_tangent (τ : FaithfulDensity β) (A : Tangent α) :
    mapTangent CPTPMap.traceLeft (mapTangent (prepare τ) A) = A :=
  Subtype.ext (Subtype.ext (erase_prepare τ A.val.val))

/-- For a classical binary flag, preparation forms the two weighted diagonal blocks. -/
theorem prepare_binary_apply (p : CencovPetz.Simplex (Fin 2)) (X : Mat α) :
    (prepare (diagonalFaithful p)).map X =
      PetzFlagErasure.flaggedBlocks ((p.p 0 : ℂ) • X) ((p.p 1 : ℂ) • X) := by
  rw [prepare_apply]
  ext ⟨a, i⟩ ⟨b, j⟩
  change (diagonalFaithful p).val a b * X i j = _
  fin_cases a <;> fin_cases b <;>
    simp [diagonalFaithful, diagonalMatrix, PetzFlagErasure.flaggedBlocks]

omit [DecidableEq β] in
private theorem mapTangent_add (Φ : CPTPMap α β ℂ) (A B : Tangent α) :
    mapTangent Φ (A + B) = mapTangent Φ A + mapTangent Φ B :=
  Subtype.ext (Subtype.ext (Φ.map.map_add A.val.val B.val.val))

end Channels

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Inserting a faithful independent flag preserves every monotone metric's squared length. -/
theorem metric_flag_sq (G : MonotoneMetricFamily) (τ : FaithfulDensity β)
    (ρ : FaithfulDensity α) (A : Tangent α) :
    G.g (mapFaithful (prepare τ) ρ (prepare_posDef τ ρ))
      (mapTangent (prepare τ) A) (mapTangent (prepare τ) A) = G.g ρ A A := by
  apply le_antisymm (G.monotone (prepare τ) ρ A (prepare_posDef τ ρ))
  simpa only [erase_prepare_state, erase_prepare_tangent] using
    G.monotone CPTPMap.traceLeft (mapFaithful (prepare τ) ρ (prepare_posDef τ ρ))
      (mapTangent (prepare τ) A) (erase_prepare_posDef τ ρ)

/-- Inserting a faithful independent flag preserves the symmetric bilinear metric. -/
theorem metric_flag (G : MonotoneMetricFamily) (τ : FaithfulDensity β)
    (ρ : FaithfulDensity α) (A B : Tangent α) :
    G.g (mapFaithful (prepare τ) ρ (prepare_posDef τ ρ))
      (mapTangent (prepare τ) A) (mapTangent (prepare τ) B) = G.g ρ A B := by
  have hA := metric_flag_sq G τ ρ A
  have hB := metric_flag_sq G τ ρ B
  have hAB := metric_flag_sq G τ ρ (A + B)
  rw [mapTangent_add] at hAB
  simp only [map_add, LinearMap.add_apply] at hAB
  rw [G.symm _ (mapTangent (prepare τ) B) (mapTangent (prepare τ) A),
    G.symm ρ B A] at hAB
  linarith

end PetzFlagIsometry
