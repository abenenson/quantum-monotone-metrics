/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.RecoverableTangents
import QuantumMonotoneMetrics.UnitaryCovariance

/-!
# Compression of faithful spectator coordinates

Keep a marked pair of basis indices coherent and aggregate the diagonal mass of every other
index into the third coordinate of `Fin 3`. If there is at least one unmarked index, a reverse
channel prepares the original spectator distribution from that coordinate. Recovery of the
faithful state and the marked tangent pair gives invariance of their metric pairing under
compression. The binary case is covered by
`PetzPairCoefficientScaling.pairCoefficient_eq_div_of_scaled`.

## Main results

* `compress` is a bundled CPTP channel for a finite input alphabet with two distinct marked indices.
* `reprepare` and the faithful three-level comparison `metric_spectators` require at least one
  unmarked index.
* `metric_coefficient_eq_of_marked_masses` equates the pair coefficients when the corresponding
  marked masses agree. Each alphabet must have two distinct marked indices and at least one
  unmarked index.
-/

open scoped BigOperators ComplexOrder

noncomputable section

namespace PetzFaithfulSpectators

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzUnitaryCovariance

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An index outside the marked pair. -/
abbrev Spectator (i j : α) := {s : α // s ≠ i ∧ s ≠ j}

private theorem split_sum {M : Type} [AddCommMonoid M] {i j : α} (hij : i ≠ j)
    (f : α → M) : f i + (f j + ∑ s : Spectator i j, f s.val) = ∑ a, f a := by
  have hs (a : α) : a ∈ (Finset.univ.erase i).erase j ↔ a ≠ i ∧ a ≠ j := by
    simp [and_comm]
  rw [← Finset.sum_subtype _ hs f,
    Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- Total probability mass of the spectator coordinates. -/
def tailMass (i j : α) (p : Simplex α) : ℝ := ∑ s : Spectator i j, p.p s.val

/-- Every spectator has positive probability at an interior state. -/
theorem tailMass_pos {i j : α} (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    0 < tailMass i j p := by
  obtain ⟨s⟩ := hs
  exact Finset.sum_pos' (fun a _ ↦ (p.pos a.val).le) ⟨s, Finset.mem_univ s, p.pos s.val⟩

/-- The total spectator mass is determined by the two marked probabilities. -/
theorem tailMass_eq {i j : α} (hij : i ≠ j) (p : Simplex α) :
    tailMass i j p = 1 - p.p i - p.p j := by
  have h := (split_sum hij p.p).trans p.sum_eq_one
  change p.p i + (p.p j + tailMass i j p) = 1 at h
  linarith

/-- The three-level state carries the two marked probabilities and their remaining mass. -/
def compressSimplex {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    Simplex (Fin 3) where
  p := ![p.p i, p.p j, tailMass i j p]
  pos a := by
    fin_cases a
    · exact p.pos i
    · exact p.pos j
    · exact tailMass_pos hs p
  sum_eq_one := by
    simpa [Fin.sum_univ_three, tailMass, add_assoc] using
      (split_sum hij p.p).trans p.sum_eq_one

/-- Conditional probability of a spectator given that the index is outside the marked pair. -/
def spectatorWeight {i j : α} (p : Simplex α) (s : Spectator i j) : ℝ :=
  p.p s.val / tailMass i j p

private theorem weight_sum {i j : α} (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    (∑ s : Spectator i j, spectatorWeight p s) = 1 := by
  simp only [spectatorWeight, ← Finset.sum_div]
  change tailMass i j p / tailMass i j p = 1
  exact div_self (tailMass_pos hs p).ne'

private theorem weight_mul_tailMass {i j : α} (hs : Nonempty (Spectator i j))
    (p : Simplex α) (s : Spectator i j) :
    (spectatorWeight p s : ℂ) * (tailMass i j p : ℂ) = (p.p s.val : ℂ) := by
  rw [← Complex.ofReal_mul, spectatorWeight, div_mul_cancel₀ _ (tailMass_pos hs p).ne']

private theorem weightSqrt_sq {i j : α} (p : Simplex α) (s : Spectator i j) :
    (Real.sqrt (spectatorWeight p s) : ℂ) * (Real.sqrt (spectatorWeight p s) : ℂ) =
      (spectatorWeight p s : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
  exact div_nonneg (p.pos s.val).le (tailMass_pos ⟨s⟩ p).le

private def pairKraus {β : Type} [DecidableEq β] (i j : α) (a b : β) : Matrix β α ℂ :=
  Matrix.single a i 1 + Matrix.single b j 1

omit [Fintype α] in
private theorem pairKraus_adjoint_mul {β : Type} [Fintype β] [DecidableEq β]
    (i j : α) {a b : β} (hab : a ≠ b) :
    (pairKraus i j a b).conjTranspose * pairKraus i j a b =
      Matrix.single i i 1 + Matrix.single j j 1 := by
  simp [pairKraus, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.add_mul, Matrix.mul_add, hab, hab.symm]

private theorem pairKraus_mul_mul_adjoint {β : Type} [DecidableEq β]
    (i j : α) (a b : β) (X : Mat α) :
    pairKraus i j a b * X * (pairKraus i j a b).conjTranspose =
      Matrix.single a a (X i i) + Matrix.single a b (X i j) +
        (Matrix.single b a (X j i) + Matrix.single b b (X j j)) := by
  simp [pairKraus, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.add_mul, Matrix.mul_add]
  abel

private theorem ofKraus_apply {β κ : Type} [Fintype β] [Fintype κ]
    (K : κ → Matrix β α ℂ)
    (h : (∑ k, (K k).conjTranspose * K k) = 1) (X : Mat α) :
    (CPTPMap.of_kraus_CPTPMap K h).map X = ∑ k, K k * X * (K k).conjTranspose := by
  change MatrixMap.of_kraus K K X = _
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private def compressKraus (i j : α) : Option (Spectator i j) → Matrix (Fin 3) α ℂ
  | none => pairKraus i j 0 1
  | some s => Matrix.single 2 s.val 1

private theorem compress_normalization {i j : α} (hij : i ≠ j) :
    (∑ k, (compressKraus i j k).conjTranspose * compressKraus i j k) = 1 := by
  rw [Fintype.sum_option]
  simp only [compressKraus, pairKraus_adjoint_mul i j (by decide : (0 : Fin 3) ≠ 1),
    Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [add_assoc, split_sum hij (fun a ↦ Matrix.single a a (1 : ℂ)), Matrix.sum_single_one]

/-- Preserve the marked pair as a coherent block and merge the other coordinates into level two. -/
def compress {i j : α} (hij : i ≠ j) : CPTPMap α (Fin 3) ℂ :=
  CPTPMap.of_kraus_CPTPMap (compressKraus i j) (compress_normalization hij)

private def reprepareKraus {i j : α} (p : Simplex α) :
    Option (Spectator i j) → Matrix α (Fin 3) ℂ
  | none => pairKraus 0 1 i j
  | some s => Matrix.single s.val 2 (Real.sqrt (spectatorWeight p s) : ℂ)

private theorem reprepare_normalization {i j : α} (hij : i ≠ j)
    (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    (∑ k, (reprepareKraus (i := i) (j := j) p k).conjTranspose * reprepareKraus p k) = 1 := by
  rw [Fintype.sum_option]
  simp only [reprepareKraus, pairKraus_adjoint_mul (0 : Fin 3) 1 hij,
    Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
    Matrix.single_mul_single_same, weightSqrt_sq]
  have ht : (∑ s : Spectator i j,
      Matrix.single (2 : Fin 3) (2 : Fin 3) (spectatorWeight p s : ℂ)) =
      Matrix.single 2 2 1 := by
    calc
      _ = (Matrix.single 2 2 (∑ s : Spectator i j, (spectatorWeight p s : ℂ)) : Mat (Fin 3)) :=
        (map_sum (Matrix.singleAddMonoidHom (α := ℂ) (2 : Fin 3) (2 : Fin 3))
          (fun s : Spectator i j ↦ (spectatorWeight p s : ℂ)) Finset.univ).symm
      _ = _ := by rw [← Complex.ofReal_sum, weight_sum hs p, Complex.ofReal_one]
  calc
    _ = Matrix.single (0 : Fin 3) 0 1 + Matrix.single 1 1 1 + Matrix.single 2 2 1 :=
      congrArg (fun Y : Mat (Fin 3) ↦ Matrix.single 0 0 1 + Matrix.single 1 1 1 + Y) ht
    _ = _ := by
      rw [← Fin.sum_univ_three (fun a ↦ Matrix.single a a (1 : ℂ)), Matrix.sum_single_one]

/-- Preserve the marked pair and prepare the conditional spectator distribution from level two. -/
def reprepare {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    CPTPMap (Fin 3) α ℂ :=
  CPTPMap.of_kraus_CPTPMap (reprepareKraus p) (reprepare_normalization hij hs p)

/-- The compression keeps the marked block and aggregates the spectator diagonal entries. -/
theorem compress_apply {i j : α} (hij : i ≠ j) (X : Mat α) :
    (compress hij).map X = Matrix.single 0 0 (X i i) + Matrix.single 0 1 (X i j) +
      (Matrix.single 1 0 (X j i) + Matrix.single 1 1 (X j j)) +
      Matrix.single 2 2 (∑ s : Spectator i j, X s.val s.val) := by
  rw [compress, ofKraus_apply, Fintype.sum_option]
  simp only [compressKraus, pairKraus_mul_mul_adjoint, Matrix.conjTranspose_single,
    star_one, Matrix.single_mul_mul_single, one_mul, mul_one]
  congr 1
  exact (map_sum (Matrix.singleAddMonoidHom (α := ℂ) (2 : Fin 3) 2)
    (fun s : Spectator i j ↦ X s.val s.val) Finset.univ).symm

/-- Re-preparation keeps the marked block and puts weighted mass on each spectator. -/
theorem reprepare_apply {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j))
    (p : Simplex α) (X : Mat (Fin 3)) :
    (reprepare hij hs p).map X = Matrix.single i i (X 0 0) + Matrix.single i j (X 0 1) +
      (Matrix.single j i (X 1 0) + Matrix.single j j (X 1 1)) +
      ∑ s : Spectator i j, Matrix.single s.val s.val ((spectatorWeight p s : ℂ) * X 2 2) := by
  rw [reprepare, ofKraus_apply, Fintype.sum_option]
  have hw (s : Spectator i j) : (Real.sqrt (spectatorWeight p s) : ℂ) * X 2 2 *
      (Real.sqrt (spectatorWeight p s) : ℂ) = (spectatorWeight p s : ℂ) * X 2 2 := by
    rw [mul_right_comm, weightSqrt_sq]
  simp only [reprepareKraus, pairKraus_mul_mul_adjoint, Matrix.conjTranspose_single,
    Complex.star_def, Complex.conj_ofReal, Matrix.single_mul_mul_single, hw]

private theorem density_eq_diagonal (p : Simplex α) :
    (diagonalFaithful p).val = Matrix.diagonal (fun a ↦ (p.p a : ℂ)) := by
  ext a b
  by_cases h : a = b <;> simp [diagonalFaithful, diagonalMatrix, h]

/-- Compression sends the faithful input to its canonical faithful three-level state. -/
theorem compress_state {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j)) (p : Simplex α) :
    (compress hij).map (diagonalFaithful p).val =
      (diagonalFaithful (compressSimplex hij hs p)).val := by
  rw [compress_apply]
  simp only [density_eq_diagonal]
  conv_rhs => rw [← Matrix.sum_single_eq_diagonal, Fin.sum_univ_three]
  simp [hij, hij.symm, compressSimplex, tailMass, Complex.ofReal_sum]

/-- Re-preparation recovers the entire original faithful diagonal state. -/
theorem reprepare_state {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j))
    (p : Simplex α) :
    (reprepare hij hs p).map (diagonalFaithful (compressSimplex hij hs p)).val =
      (diagonalFaithful p).val := by
  rw [reprepare_apply]
  simp only [density_eq_diagonal]
  conv_rhs => rw [← Matrix.sum_single_eq_diagonal, ← split_sum hij]
  simp [compressSimplex, add_assoc, weight_mul_tailMass hs p]

/-- Compression preserves both entries of the marked off-diagonal tangent. -/
theorem compress_tangent {i j : α} (hij : i ≠ j) (z : ℂ) :
    mapTangent (compress hij) (pairTangent hij z) =
      pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) z := by
  apply Subtype.ext
  apply Subtype.ext
  change (compress hij).map (pairTangent hij z).val.val =
    (pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) z).val.val
  rw [compress_apply, pairTangent_val, pairTangent_val]
  have hs (s : Spectator i j) : (Matrix.single i j z + Matrix.single j i (star z)) s.val s.val =
      0 := by
    simp [s.property.1.symm, s.property.2.symm]
  simp_rw [hs]
  simp [hij, hij.symm]

/-- Re-preparation preserves both entries of the marked off-diagonal tangent. -/
theorem reprepare_tangent {i j : α} (hij : i ≠ j) (hs : Nonempty (Spectator i j))
    (p : Simplex α) (z : ℂ) :
    mapTangent (reprepare hij hs p) (pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) z) =
      pairTangent hij z := by
  apply Subtype.ext
  apply Subtype.ext
  change (reprepare hij hs p).map
    (pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) z).val.val = (pairTangent hij z).val.val
  rw [reprepare_apply, pairTangent_val, pairTangent_val]
  simp [Fin.ext_iff]

/-- Spectator compression preserves the full real bilinear pairing on the marked pair. -/
theorem metric_spectators (G : MonotoneMetricFamily) {i j : α} (hij : i ≠ j)
    (hs : Nonempty (Spectator i j)) (p : Simplex α) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hij w) =
      G.g (diagonalFaithful (compressSimplex hij hs p))
        (pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) z)
        (pairTangent (i := (0 : Fin 3)) (j := 1) (by decide) w) := by
  have recover (u : ℂ) :
      mapTangent (reprepare hij hs p) (mapTangent (compress hij) (pairTangent hij u)) =
        pairTangent hij u := by
    rw [compress_tangent, reprepare_tangent]
  simpa only [compress_tangent] using
    (G.metric_map_eq_of_recover (compress hij) (reprepare hij hs p) (diagonalFaithful p)
      (diagonalFaithful (compressSimplex hij hs p)) (compress_state hij hs p)
      (reprepare_state hij hs p) (pairTangent hij z) (pairTangent hij w)
      (recover z) (recover w)).symm

/-- Equal marked probabilities give the same canonical three-level state. -/
theorem compressSimplex_eq_of_marked_masses {β : Type} [Fintype β] [DecidableEq β]
    {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) (hs : Nonempty (Spectator i j))
    (ht : Nonempty (Spectator k l)) (p : Simplex α) (q : Simplex β)
    (hi : p.p i = q.p k) (hj : p.p j = q.p l) :
    compressSimplex hij hs p = compressSimplex hkl ht q := by
  apply Simplex.ext
  funext a
  fin_cases a
  · exact hi
  · exact hj
  · change tailMass i j p = tailMass k l q
    rw [tailMass_eq hij, tailMass_eq hkl, hi, hj]

/-- Equal marked probabilities give the same pairing, across any alphabets with spectators. -/
theorem metric_eq_of_marked_masses (G : MonotoneMetricFamily) {β : Type}
    [Fintype β] [DecidableEq β] {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l)
    (hs : Nonempty (Spectator i j)) (ht : Nonempty (Spectator k l))
    (p : Simplex α) (q : Simplex β)
    (hi : p.p i = q.p k) (hj : p.p j = q.p l) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hij w) =
      G.g (diagonalFaithful q) (pairTangent hkl z) (pairTangent hkl w) := by
  rw [metric_spectators G hij hs p, metric_spectators G hkl ht q,
    compressSimplex_eq_of_marked_masses hij hkl hs ht p q hi hj]

/-- The real coefficient of the marked pair depends only on its two probabilities. -/
theorem metric_coefficient_eq_of_marked_masses (G : MonotoneMetricFamily) {β : Type}
    [Fintype β] [DecidableEq β] {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l)
    (hs : Nonempty (Spectator i j)) (ht : Nonempty (Spectator k l))
    (p : Simplex α) (q : Simplex β) (hi : p.p i = q.p k) (hj : p.p j = q.p l) :
    G.g (diagonalFaithful p) (pairTangent hij 1) (pairTangent hij 1) =
      G.g (diagonalFaithful q) (pairTangent hkl 1) (pairTangent hkl 1) :=
  metric_eq_of_marked_masses G hij hkl hs ht p q hi hj 1 1

end PetzFaithfulSpectators
