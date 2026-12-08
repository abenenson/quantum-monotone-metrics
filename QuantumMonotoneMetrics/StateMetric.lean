/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import CencovPetz.MonotoneMetric
import QuantumInfo.Channels.CPTP
import Mathlib.Analysis.Matrix.Order

/-!
# Faithful quantum state metrics

Use the real subspace of traceless Hermitian matrices for tangent vectors at faithful
states. Bundle contraction under rectangular CPTP maps whose output is faithful at the
chosen input. The classical diagonal embeddings work on arbitrary finite alphabets.

## Main definitions

* `FaithfulDensity` and `Tangent` give the state and real tangent types.
* `MonotoneMetricFamily` bundles the bilinear forms and their contraction.
* `diagonalFaithful` and `diagonalTangent` embed the classical state and tangent.
-/

open scoped MatrixOrder ComplexOrder

noncomputable section

namespace QuantumMonotoneMetrics

open CencovPetz

universe u v

/-- Complex square matrices indexed by a finite alphabet. -/
abbrev Mat (α : Type u) := Matrix α α ℂ

/-- A faithful density matrix, with the ordinary unnormalized matrix trace. -/
def FaithfulDensity (α : Type u) [Fintype α] := {ρ : Mat α // ρ.PosDef ∧ ρ.trace = 1}

/-- The real module of Hermitian matrices. -/
abbrev Hermitian (α : Type u) := selfAdjoint.submodule ℝ (Mat α)

/-- The real trace on Hermitian matrices. -/
def hermitianTrace (α : Type u) [Fintype α] : Hermitian α →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap α ℝ ℂ).comp (Hermitian α).subtype)

/-- Traceless Hermitian tangent vectors, using the real trace. -/
abbrev Tangent (α : Type u) [Fintype α] := LinearMap.ker (hermitianTrace α)

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- The complex trace of every tangent is zero. -/
theorem tangent_trace_eq_zero (A : Tangent α) : A.val.val.trace = 0 := by
  have hSelf : IsSelfAdjoint A.val.val.trace := by
    change star A.val.val.trace = A.val.val.trace
    rw [← Matrix.trace_conjTranspose]
    exact congrArg Matrix.trace (show A.val.val.conjTranspose = A.val.val from A.val.property)
  exact Complex.ext A.property ((Complex.im_eq_zero_iff_isSelfAdjoint _).2 hSelf)

/-- The matrix underlying a real diagonal state or tangent. -/
def diagonalMatrix (x : α → ℝ) : Mat α := by
  classical
  exact Matrix.diagonal (fun i ↦ (x i : ℂ))

/-- Embed an interior probability vector as a faithful diagonal state. -/
def diagonalFaithful (p : Simplex α) : FaithfulDensity α := by
  classical
  refine ⟨diagonalMatrix p.p, Matrix.PosDef.diagonal (fun i ↦ ?_), ?_⟩
  · exact_mod_cast p.pos i
  · rw [diagonalMatrix, Matrix.trace_diagonal, ← Complex.ofReal_sum, p.sum_eq_one,
      Complex.ofReal_one]

private def diagonalTangentFun (u : tangentSpace (α := α)) : Tangent α := by
  classical
  let M : Mat α := diagonalMatrix u
  have hM : M.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  refine ⟨⟨M, hM⟩, ?_⟩
  have hu : ∑ i, (u : α → ℝ) i = 0 := (tangentSpace.mem_iff (α := α)).mp u.property
  change (Matrix.trace M).re = 0
  show (Matrix.trace (diagonalMatrix (u : α → ℝ))).re = 0
  rw [diagonalMatrix, Matrix.trace_diagonal, ← Complex.ofReal_sum, hu, Complex.ofReal_zero,
    Complex.zero_re]

/-- Embed a zero-sum tangent as a traceless Hermitian diagonal matrix, real linearly. -/
def diagonalTangent : tangentSpace (α := α) →ₗ[ℝ] Tangent α where
  toFun := diagonalTangentFun
  map_add' u v := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    change diagonalMatrix ((u + v : tangentSpace α) : α → ℝ) =
      diagonalMatrix (u : α → ℝ) + diagonalMatrix (v : α → ℝ)
    simp [diagonalMatrix, Matrix.diagonal_add]
  map_smul' t u := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    change diagonalMatrix ((t • u : tangentSpace α) : α → ℝ) =
      t • diagonalMatrix (u : α → ℝ)
    rw [diagonalMatrix, diagonalMatrix, ← Matrix.diagonal_smul]
    congr
    funext i
    simp [Complex.real_smul]

/-- The diagonal embedding is injective on classical tangents. -/
theorem diagonalTangent_injective : Function.Injective (diagonalTangent (α := α)) := by
  classical
  intro u v huv
  have h : diagonalMatrix (u : α → ℝ) = diagonalMatrix (v : α → ℝ) :=
    congrArg (fun z : Tangent α ↦ z.val.val) huv
  apply Subtype.ext
  funext i
  exact Complex.ofReal_injective (congrFun (Matrix.diagonal_injective h) i)

/-- A channel pushes forward real traceless Hermitian tangents. -/
def mapTangent [DecidableEq α] (Φ : CPTPMap α β ℂ) (A : Tangent α) : Tangent β := by
  have hHermitian : (Φ.map A.val.val).IsHermitian :=
    Φ.toPTPMap.toPMap.pos.IsHermitianPreserving A.val.property
  refine ⟨⟨Φ.map A.val.val, hHermitian⟩, ?_⟩
  have hTrace : (Matrix.trace A.val.val).re = 0 := A.property
  change (Matrix.trace (Φ.map A.val.val)).re = 0
  rw [Φ.TP _, hTrace]

/-- A channel pushes forward a faithful density when its output is positive definite. -/
def mapFaithful [DecidableEq α] (Φ : CPTPMap α β ℂ) (ρ : FaithfulDensity α)
    (h : (Φ.map ρ.val).PosDef) : FaithfulDensity β :=
  ⟨Φ.map ρ.val, h, (Φ.TP _).trans ρ.property.2⟩

/-- A real bilinear metric family that contracts under every faithful-output rectangular channel. -/
structure MonotoneMetricFamily where
  /-- The real bilinear form at a faithful state. -/
  g : ∀ {α : Type} [Fintype α], FaithfulDensity α → LinearMap.BilinForm ℝ (Tangent α)
  /-- The bilinear form is symmetric. -/
  symm : ∀ {α : Type} [Fintype α] (ρ : FaithfulDensity α) (A B : Tangent α),
    g ρ A B = g ρ B A
  /-- Every nonzero tangent has positive squared length. -/
  pos : ∀ {α : Type} [Fintype α] (ρ : FaithfulDensity α) (A : Tangent α),
    A ≠ 0 → 0 < g ρ A A
  /-- Rectangular channels with faithful output contract squared length. -/
  monotone : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (Φ : CPTPMap α β ℂ) (ρ : FaithfulDensity α) (A : Tangent α)
    (h : (Φ.map ρ.val).PosDef),
    g (mapFaithful Φ ρ h) (mapTangent Φ A) (mapTangent Φ A) ≤ g ρ A A

end QuantumMonotoneMetrics
