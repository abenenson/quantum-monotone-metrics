/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.RecoverableTangents

/-!
# Unitary covariance of monotone metrics

A unitary channel and its inverse preserve faithfulness and give opposite metric
inequalities. Diagonal unitaries fix diagonal states and rotate the two real
coordinates of each off-diagonal Hermitian pair.
-/

open scoped MatrixOrder ComplexOrder

noncomputable section

namespace PetzUnitaryCovariance

open QuantumMonotoneMetrics

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The bundled unitary channel acts on every matrix by unitary conjugation. -/
theorem unitary_apply (U : Matrix.unitaryGroup α ℂ) (X : Mat α) :
    (CPTPMap.ofUnitary U).map X = U.val * X * star U.val := rfl

/-- Conjugation by a unitary preserves positive definiteness. -/
theorem unitary_posDef (U : Matrix.unitaryGroup α ℂ) (ρ : FaithfulDensity α) :
    ((CPTPMap.ofUnitary U).map ρ.val).PosDef := by
  rw [unitary_apply]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mpr
    ρ.property.1

/-- Applying the adjoint unitary channel recovers every input matrix. -/
theorem inverse_unitary_apply (U : Matrix.unitaryGroup α ℂ) (X : Mat α) :
    (CPTPMap.ofUnitary U⁻¹).map ((CPTPMap.ofUnitary U).map X) = X := by
  rw [unitary_apply, unitary_apply]
  change star U.val * (U.val * X * star U.val) * star (star U.val) = X
  rw [star_star, ← mul_assoc (star U.val) (U.val * X),
    ← mul_assoc (star U.val) U.val, Unitary.coe_star_mul_self U, one_mul,
    mul_assoc, Unitary.coe_star_mul_self U, mul_one]

/-- Composing the two bundled channels gives the identity channel. -/
theorem inverse_unitary_compose (U : Matrix.unitaryGroup α ℂ) :
    (CPTPMap.ofUnitary U⁻¹).compose (CPTPMap.ofUnitary U) = CPTPMap.id := by
  apply CPTPMap.ext
  apply LinearMap.ext
  exact inverse_unitary_apply U

/-- Conjugate a faithful state by the bundled unitary channel. -/
def conjugateState (U : Matrix.unitaryGroup α ℂ) (ρ : FaithfulDensity α) : FaithfulDensity α :=
  mapFaithful (CPTPMap.ofUnitary U) ρ (unitary_posDef U ρ)

/-- Conjugate a tangent by the bundled unitary channel. -/
def conjugateTangent (U : Matrix.unitaryGroup α ℂ) (A : Tangent α) : Tangent α :=
  mapTangent (CPTPMap.ofUnitary U) A

/-- The inverse unitary channel recovers the original faithful state. -/
@[simp] theorem inverse_conjugateState (U : Matrix.unitaryGroup α ℂ) (ρ : FaithfulDensity α) :
    conjugateState U⁻¹ (conjugateState U ρ) = ρ :=
  Subtype.ext (inverse_unitary_apply U ρ.val)

/-- The inverse unitary channel recovers the original tangent. -/
@[simp] theorem inverse_conjugateTangent (U : Matrix.unitaryGroup α ℂ) (A : Tangent α) :
    conjugateTangent U⁻¹ (conjugateTangent U A) = A :=
  Subtype.ext (Subtype.ext (inverse_unitary_apply U A.val.val))

/-- Unitary conjugation preserves squared length for every monotone metric family. -/
theorem metric_unitary_sq (G : MonotoneMetricFamily) (U : Matrix.unitaryGroup α ℂ)
    (ρ : FaithfulDensity α) (A : Tangent α) :
    G.g (conjugateState U ρ) (conjugateTangent U A) (conjugateTangent U A) = G.g ρ A A := by
  exact G.metric_map_sq_of_recover (CPTPMap.ofUnitary U) (CPTPMap.ofUnitary U⁻¹)
    ρ (conjugateState U ρ) rfl (inverse_unitary_apply U ρ.val) A (inverse_conjugateTangent U A)

/-- Unitary conjugation preserves the symmetric bilinear metric. -/
theorem metric_unitary (G : MonotoneMetricFamily) (U : Matrix.unitaryGroup α ℂ)
    (ρ : FaithfulDensity α) (A B : Tangent α) :
    G.g (conjugateState U ρ) (conjugateTangent U A) (conjugateTangent U B) = G.g ρ A B := by
  exact G.metric_map_eq_of_recover (CPTPMap.ofUnitary U) (CPTPMap.ofUnitary U⁻¹)
    ρ (conjugateState U ρ) rfl (inverse_unitary_apply U ρ.val) A B
    (inverse_conjugateTangent U A) (inverse_conjugateTangent U B)

/-- The diagonal unitary with the specified phases on its diagonal. -/
def diagonalUnitary (phase : α → unitary ℂ) : Matrix.unitaryGroup α ℂ := by
  refine ⟨Matrix.diagonal (fun a ↦ (phase a).val), Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  exact Unitary.coe_mul_star_self (phase a)

/-- A diagonal unitary multiplies the `(a,b)` matrix entry by the two phases. -/
theorem diagonalUnitary_apply (phase : α → unitary ℂ) (X : Mat α) (a b : α) :
    ((CPTPMap.ofUnitary (diagonalUnitary phase)).map X) a b =
      (phase a).val * X a b * star (phase b).val := by
  rw [unitary_apply]
  change (Matrix.diagonal (fun k ↦ (phase k).val) * X *
      star (Matrix.diagonal (fun k ↦ (phase k).val))) a b = _
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl

private theorem diagonalUnitary_diagonalMatrix (phase : α → unitary ℂ) (d : α → ℝ) :
    (CPTPMap.ofUnitary (diagonalUnitary phase)).map (diagonalMatrix d) = diagonalMatrix d := by
  ext a b
  rw [diagonalUnitary_apply]
  by_cases hab : a = b
  · subst b
    rw [mul_right_comm, ← Unitary.coe_star (U := phase a), Unitary.coe_mul_star_self, one_mul]
  · simp only [diagonalMatrix, Matrix.diagonal_apply, ite_eq_right hab, mul_zero, zero_mul]

/-- Diagonal unitaries fix every faithful diagonal state. -/
@[simp] theorem diagonalUnitary_diagonalFaithful (phase : α → unitary ℂ)
    (p : CencovPetz.Simplex α) :
    conjugateState (diagonalUnitary phase) (diagonalFaithful p) = diagonalFaithful p :=
  Subtype.ext (diagonalUnitary_diagonalMatrix phase p.p)

/-- Diagonal unitaries fix every classical diagonal tangent. -/
@[simp] theorem diagonalUnitary_diagonalTangent (phase : α → unitary ℂ)
    (v : CencovPetz.tangentSpace α) :
    conjugateTangent (diagonalUnitary phase) (diagonalTangent v) = diagonalTangent v :=
  Subtype.ext (Subtype.ext (diagonalUnitary_diagonalMatrix phase v))

/-- The Hermitian tangent with entry `z` at `(i,j)` and its conjugate at `(j,i)`. -/
def pairTangent {i j : α} (hij : i ≠ j) (z : ℂ) : Tangent α := by
  let M := Matrix.single i j z + Matrix.single j i (star z)
  have hM : M.IsHermitian := by
    simpa only [M, Matrix.conjTranspose_single] using
      Matrix.isHermitian_add_transpose_self (Matrix.single i j z)
  refine ⟨⟨M, hM⟩, ?_⟩
  change M.trace.re = 0
  rw [show M = Matrix.single i j z + Matrix.single j i (star z) from rfl,
    Matrix.trace_add, Matrix.trace_single_eq_of_ne i j z hij,
    Matrix.trace_single_eq_of_ne j i (star z) (Ne.symm hij), add_zero, Complex.zero_re]

/-- The entry used to specify a pair tangent is recovered at `(i,j)`. -/
@[simp] theorem pairTangent_entry {i j : α} (hij : i ≠ j) (z : ℂ) :
    (pairTangent hij z).val.val i j = z := by
  simp [pairTangent, hij, Ne.symm hij]

/-- Diagonal phase conjugation rotates an off-diagonal Hermitian pair. -/
theorem diagonalUnitary_pairTangent (phase : α → unitary ℂ) {i j : α}
    (hij : i ≠ j) (z : ℂ) :
    conjugateTangent (diagonalUnitary phase) (pairTangent hij z) =
      pairTangent hij ((phase i).val * z * star (phase j).val) := by
  apply Subtype.ext
  apply Subtype.ext
  ext a b
  change ((CPTPMap.ofUnitary (diagonalUnitary phase)).map (pairTangent hij z).val.val) a b = _
  rw [diagonalUnitary_apply]
  by_cases h₁ : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h₁
    simp only [pairTangent_entry]
  by_cases h₂ : j = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [pairTangent, hij, Ne.symm hij, mul_comm, mul_left_comm, mul_assoc]
  simp [pairTangent, h₁, h₂]

/-- The underlying matrix of an off-diagonal tangent. -/
theorem pairTangent_val {i j : α} (hij : i ≠ j) (z : ℂ) :
    (pairTangent hij z).val.val = Matrix.single i j z + Matrix.single j i (star z) := rfl

/-- The off-diagonal embedding is real linear in its complex entry. -/
def pairTangentLinear {i j : α} (hij : i ≠ j) : ℂ →ₗ[ℝ] Tangent α where
  toFun := pairTangent hij
  map_add' z w := by
    apply Subtype.ext
    apply Subtype.ext
    change (pairTangent hij (z + w)).val.val =
      (pairTangent hij z).val.val + (pairTangent hij w).val.val
    simp only [pairTangent_val, star_add, Matrix.single_add]
    ac_rfl
  map_smul' t z := by
    apply Subtype.ext
    apply Subtype.ext
    change (pairTangent hij (t • z)).val.val = t • (pairTangent hij z).val.val
    simp only [pairTangent_val, star_smul, star_trivial, smul_add, Matrix.smul_single]

private theorem pairTangent_neg {i j : α} (hij : i ≠ j) (z : ℂ) :
    pairTangent hij (-z) = (-1 : ℝ) • pairTangent hij z := by
  have hz : (-1 : ℝ) • z = -z := by simp
  change pairTangentLinear hij (-z) = (-1 : ℝ) • pairTangentLinear hij z
  rw [← hz, map_smul]

/-- Choose a single phase at coordinate `i`, with phase one elsewhere. -/
def phaseAt (i : α) (z : unitary ℂ) (a : α) : unitary ℂ := if a = i then z else 1

/-- A common phase rotation of the two pair tangents preserves their metric pairing. -/
theorem metric_pair_phase (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) (u : unitary ℂ) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij (u.val * z)) (pairTangent hij (u.val * w)) =
      G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hij w) := by
  have h := metric_unitary G (diagonalUnitary (phaseAt i u)) (diagonalFaithful p)
    (pairTangent hij z) (pairTangent hij w)
  simp only [diagonalUnitary_diagonalFaithful, diagonalUnitary_pairTangent] at h
  simpa [phaseAt, Ne.symm hij] using h

private def quarterPhase : unitary ℂ := by
  refine ⟨Complex.I, ?_⟩
  constructor <;> simp [Complex.I_mul_I]

/-- The real and imaginary off-diagonal tangents have the same squared length. -/
theorem metric_pair_real_imag_sq (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) :
    G.g (diagonalFaithful p) (pairTangent hij Complex.I) (pairTangent hij Complex.I) =
      G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij 1) := by
  simpa only [quarterPhase, mul_one] using metric_pair_phase G p hij quarterPhase 1 1

/-- The real and imaginary off-diagonal tangents are orthogonal. -/
theorem metric_pair_real_imag (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) :
    G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij Complex.I) = 0 := by
  have h := metric_pair_phase G p hij quarterPhase 1 Complex.I
  simp only [quarterPhase, mul_one, Complex.I_mul_I, pairTangent_neg, map_smul, smul_eq_mul] at h
  rw [G.symm _ (pairTangent hij Complex.I) (pairTangent hij 1)] at h
  linarith

private theorem pairTangent_coordinates {i j : α} (hij : i ≠ j) (z : ℂ) :
    pairTangent hij z = z.re • pairTangent hij 1 + z.im • pairTangent hij Complex.I := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  change pairTangentLinear hij z =
    z.re • pairTangentLinear hij 1 + z.im • pairTangentLinear hij Complex.I
  exact (congrArg (pairTangentLinear hij) h).symm.trans (by simp only [map_add, map_smul])

/-- Each off-diagonal pair has a single real coefficient multiplying its Euclidean pairing. -/
theorem metric_pair (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hij w) =
      G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij 1) *
        (z.re * w.re + z.im * w.im) := by
  calc
    _ = G.g (diagonalFaithful p)
          (z.re • pairTangent hij 1 + z.im • pairTangent hij Complex.I)
          (w.re • pairTangent hij 1 + w.im • pairTangent hij Complex.I) :=
      congrArg₂ (fun A B ↦ G.g (diagonalFaithful p) A B)
        (pairTangent_coordinates hij z) (pairTangent_coordinates hij w)
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        metric_pair_real_imag_sq G p hij, metric_pair_real_imag G p hij,
        show G.g (diagonalFaithful p) (pairTangent hij Complex.I) (pairTangent hij 1) = 0 from
          (G.symm _ _ _).trans (metric_pair_real_imag G p hij)]
      ring

/-- The real coefficient of every off-diagonal pair is strictly positive. -/
theorem metric_pair_pos (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) :
    0 < G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij 1) := by
  apply G.pos
  intro h
  have hEntry := congrArg (fun A : Tangent α ↦ A.val.val i j) h
  change (pairTangent hij 1).val.val i j = 0 at hEntry
  simp only [pairTangent_entry, one_ne_zero] at hEntry

/-- Reversing a pair conjugates the complex coordinate and represents the same tangent. -/
theorem pairTangent_swap {i j : α} (hij : i ≠ j) (z : ℂ) :
    pairTangent (Ne.symm hij) (star z) = pairTangent hij z := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [pairTangent_val, star_star, add_comm]

private def signPhase : unitary ℂ := -(1 : unitary ℂ)

private theorem phaseAt_sign_pair {i j : α} (hij : i ≠ j) (z : ℂ) :
    conjugateTangent (diagonalUnitary (phaseAt i signPhase)) (pairTangent hij z) =
      (-1 : ℝ) • pairTangent hij z := by
  rw [diagonalUnitary_pairTangent, ← pairTangent_neg]
  congr 1
  simp [phaseAt, Ne.symm hij, signPhase, Unitary.coe_neg]

private theorem phaseAt_other_pair {i k l : α} (hkl : k ≠ l) (hki : k ≠ i) (hli : l ≠ i)
    (u : unitary ℂ) (w : ℂ) :
    conjugateTangent (diagonalUnitary (phaseAt i u)) (pairTangent hkl w) = pairTangent hkl w := by
  rw [diagonalUnitary_pairTangent]
  simp [phaseAt, hki, hli]

/-- A diagonal tangent is orthogonal to each off-diagonal pair at a diagonal state. -/
theorem metric_pair_diagonal_orthogonal (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j : α} (hij : i ≠ j) (z : ℂ) (v : CencovPetz.tangentSpace α) :
    G.g (diagonalFaithful p) (pairTangent hij z) (diagonalTangent v) = 0 := by
  have h := metric_unitary G (diagonalUnitary (phaseAt i signPhase)) (diagonalFaithful p)
    (pairTangent hij z) (diagonalTangent v)
  simp only [diagonalUnitary_diagonalFaithful, phaseAt_sign_pair,
    diagonalUnitary_diagonalTangent, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linarith

private theorem metric_pair_orthogonal_of_endpoint (G : MonotoneMetricFamily)
    (p : CencovPetz.Simplex α) {i j k l : α} (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hli : l ≠ i) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hkl w) = 0 := by
  have h := metric_unitary G (diagonalUnitary (phaseAt i signPhase)) (diagonalFaithful p)
    (pairTangent hij z) (pairTangent hkl w)
  simp only [diagonalUnitary_diagonalFaithful, phaseAt_sign_pair,
    phaseAt_other_pair hkl hki hli, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linarith

/-- Two distinct unordered off-diagonal pairs are orthogonal at a diagonal state. -/
theorem metric_distinct_pairs_orthogonal (G : MonotoneMetricFamily) (p : CencovPetz.Simplex α)
    {i j k l : α} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : (i, j) ≠ (k, l)) (hne' : (i, j) ≠ (l, k)) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hkl w) = 0 := by
  by_cases hi : i = k ∨ i = l
  · by_cases hj : j = k ∨ j = l
    · rcases hi with hik | hil <;> rcases hj with hjk | hjl
      · exact (hij (hik.trans hjk.symm)).elim
      · exact (hne (Prod.ext hik hjl)).elim
      · exact (hne' (Prod.ext hil hjk)).elim
      · exact (hij (hil.trans hjl.symm)).elim
    · have hj' := not_or.mp hj
      rw [← pairTangent_swap hij z]
      exact metric_pair_orthogonal_of_endpoint G p (Ne.symm hij) hkl
        (Ne.symm hj'.1) (Ne.symm hj'.2) (star z) w
  · have hi' := not_or.mp hi
    exact metric_pair_orthogonal_of_endpoint G p hij hkl (Ne.symm hi'.1) (Ne.symm hi'.2) z w

end PetzUnitaryCovariance
