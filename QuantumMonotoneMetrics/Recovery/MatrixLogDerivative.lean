/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Differentiating the matrix logarithm with fixed spectral projections -/

noncomputable section

open scoped Matrix.Norms.L2Operator Asymptotics ComplexOrder
open Filter Topology Matrix Unitary Asymptotics

namespace MatrixLogLoewner

/-- The divided difference of the real logarithm, including coincident points. -/
def logSlope (a t : ℝ) : ℝ :=
  if t = a then a⁻¹ else (Real.log t - Real.log a) / (t - a)

/-- The logarithm's divided difference is continuous in its second argument on the positive ray. -/
theorem continuousOn_logSlope {a : ℝ} (ha : 0 < a) :
    ContinuousOn (logSlope a) (Set.Ioi 0) := by
  intro t ht
  by_cases h : t = a
  · subst t
    have hfun : logSlope a =
        Function.update (fun x ↦ (Real.log x - Real.log a) / (x - a)) a a⁻¹ := by
      funext x
      by_cases hx : x = a <;> simp [logSlope, hx]
    rw [hfun]
    exact (Real.hasDerivAt_log ha.ne').continuousAt_div.continuousWithinAt
  · have hn : ∀ᶠ x in 𝓝 t, x ≠ a := isOpen_ne.mem_nhds h
    have heq : logSlope a =ᶠ[𝓝 t] fun x ↦ (Real.log x - Real.log a) / (x - a) :=
      hn.mono fun x hx ↦ ite_eq_right hx
    exact (((Real.continuousAt_log (ne_of_gt ht)).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h)).congr heq.symm
      |>.continuousWithinAt

/-- Multiplying the divided difference by its denominator recovers the log increment. -/
theorem sub_mul_logSlope (a t : ℝ) :
    (t - a) * logSlope a t = Real.log t - Real.log a := by
  by_cases h : t = a
  · subst t
    simp [logSlope]
  · rw [logSlope, ite_eq_right h, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "M" => Matrix n n ℂ

/-- The rank-one orthogonal projection onto a chosen eigenvector of a Hermitian matrix. -/
def spectralRow {A : M} (hA : A.IsHermitian) (i : n) : M :=
  conjStarAlgAut ℂ M hA.eigenvectorUnitary (diagonal fun j ↦ if j = i then 1 else 0)

private theorem sum_spectralRow {A : M} (hA : A.IsHermitian) :
    ∑ i, spectralRow hA i = 1 := by
  let E := conjStarAlgAut ℂ M hA.eigenvectorUnitary
  change (∑ i, E (diagonal fun j ↦ if j = i then 1 else 0)) = 1
  rw [← map_sum]
  have he : (∑ i : n, diagonal (fun j ↦ if j = i then 1 else 0) : M) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, h]
  rw [he, map_one]

private theorem spectralRow_mul_cfc {A : M} (hA : A.IsHermitian) (i : n) (f : ℝ → ℝ) :
    spectralRow hA i * cfc f A =
      (f (hA.eigenvalues i) : ℂ) • spectralRow hA i := by
  let E := conjStarAlgAut ℂ M hA.eigenvectorUnitary
  let d : M := diagonal fun j ↦ if j = i then 1 else 0
  let z : ℂ := f (hA.eigenvalues i)
  rw [hA.cfc_eq]
  change E d * E (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)) = z • E d
  rw [← map_mul E, ← map_smul E z]
  apply congrArg E
  ext j k
  rw [mul_diagonal, Matrix.smul_apply]
  by_cases hjk : j = k
  · subst k
    by_cases hji : j = i <;> simp [d, z, Function.comp_apply, hji, smul_eq_mul]
  · simp [d, hjk]

private theorem spectralRow_mul_self {A : M} (hA : A.IsHermitian) (i : n) :
    spectralRow hA i * A = (hA.eigenvalues i : ℂ) • spectralRow hA i := by
  have h := spectralRow_mul_cfc hA i (fun x ↦ x)
  rwa [cfc_id' ℝ (a := A) hA.isSelfAdjoint] at h

private theorem spectrum_pos {A : M} (hA : A.PosDef) :
    spectrum ℝ A ⊆ Set.Ioi 0 := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_pos i

private theorem cfc_mul_logSlope {B : M} (hB : B.PosDef) (a : ℝ) (ha : 0 < a) :
    (B - a • (1 : M)) * cfc (logSlope a) B =
      cfc Real.log B - Real.log a • (1 : M) := by
  have hspec := spectrum_pos hB
  have hslope := (continuousOn_logSlope ha).mono hspec
  have hlog := Real.continuousOn_log.mono fun x hx ↦ Set.mem_compl_singleton_iff.mpr
    (ne_of_gt (hspec hx))
  have hleft : ContinuousOn (fun x : ℝ ↦ x - a) (spectrum ℝ B) :=
    (continuous_id.sub continuous_const).continuousOn
  have hdiff : cfc (fun x : ℝ ↦ x - a) B = B - a • (1 : M) := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ a) B (by fun_prop) continuousOn_const,
      cfc_id' ℝ B hB.isHermitian.isSelfAdjoint,
      cfc_const a B hB.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  calc
    _ = cfc (fun x ↦ (x - a) * logSlope a x) B := by
      rw [cfc_mul _ _ B hleft hslope, hdiff]
    _ = cfc (fun x ↦ Real.log x - Real.log a) B := by
      exact cfc_congr fun x _ ↦ sub_mul_logSlope a x
    _ = _ := by
      rw [cfc_sub _ _ B hlog continuousOn_const,
        cfc_const (Real.log a) B hB.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- A finite difference of matrix logarithms factors with projections fixed at the base point. -/
theorem log_sub_log {A B : M} (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log B - cfc Real.log A =
      ∑ i, spectralRow hA.isHermitian i * (B - A) *
        cfc (logSlope (hA.isHermitian.eigenvalues i)) B := by
  conv_lhs => rw [← one_mul (cfc Real.log B - cfc Real.log A),
    ← sum_spectralRow hA.isHermitian, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let P := spectralRow hA.isHermitian i
  let a := hA.isHermitian.eigenvalues i
  have ha : 0 < a := hA.eigenvalues_pos i
  have hs : P * cfc Real.log A = (Real.log a : ℂ) • P :=
    spectralRow_mul_cfc hA.isHermitian i Real.log
  have hsa : P * A = (a : ℂ) • P := spectralRow_mul_self hA.isHermitian i
  change P * (cfc Real.log B - cfc Real.log A) =
    P * (B - A) * cfc (logSlope a) B
  rw [mul_sub, hs]
  have hPb : P * (B - A) = P * (B - a • (1 : M)) := by
    rw [mul_sub, mul_sub, hsa, mul_smul_comm, mul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hPb, mul_assoc, cfc_mul_logSlope hB a ha, mul_sub, mul_smul_comm, mul_one,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The continuous real-linear map obtained from the fixed spectral projections. -/
def logDerivative {A : M} (hA : A.IsHermitian) : M →L[ℝ] M :=
  ∑ i, ContinuousLinearMap.mulLeftRight ℝ M (spectralRow hA i)
    (cfc (logSlope (hA.eigenvalues i)) A)

/-- Evaluating the derivative gives a sum of left and right multiplications. -/
theorem logDerivative_apply {A : M} (hA : A.IsHermitian) (H : M) :
    logDerivative hA H =
      ∑ i, spectralRow hA i * H * cfc (logSlope (hA.eigenvalues i)) A := by
  simp [logDerivative, ContinuousLinearMap.mulLeftRight_apply]

private theorem tendsto_cfc_logSlope {A : M} (hA : A.PosDef) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun B : M ↦ cfc (logSlope a) B)
      (𝓝[{B : M | B.PosDef}] A) (𝓝 (cfc (logSlope a) A)) := by
  have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝ˢ (spectrum ℝ A) := by
    rw [mem_nhdsSet_iff_forall]
    exact fun x hx ↦ isOpen_Ioi.mem_nhds (spectrum_pos hA hx)
  obtain ⟨S, ⟨hS, hScompact⟩, hSpos⟩ :=
    (spectrum.isCompact (𝕜 := ℝ) A).nhdsSet_basis_isCompact.mem_iff.mp hpos
  have hlocal : ∀ᶠ B : M in 𝓝 A, spectrum ℝ B ⊆ S :=
    ((upperHemicontinuous_spectrum ℝ M).upperHemicontinuousAt A S hS).mono
      fun _ h ↦ subset_of_mem_nhdsSet h
  have hfaith : ∀ᶠ B : M in 𝓝[{B : M | B.PosDef}] A, B.PosDef :=
    self_mem_nhdsWithin (a := A) (s := {B : M | B.PosDef})
  have hself : ∀ᶠ B : M in 𝓝[{B : M | B.PosDef}] A, IsSelfAdjoint B :=
    hfaith.mono fun _ h ↦ h.isHermitian.isSelfAdjoint
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).cfc hScompact (logSlope a)
    (hlocal.filter_mono nhdsWithin_le_nhds) hself
    (subset_of_mem_nhdsSet hS) hA.isHermitian.isSelfAdjoint
    ((continuousOn_logSlope ha).mono hSpos)

/-- The matrix logarithm has a Fréchet derivative within the positive-definite locus.
Its directions may be noncommuting, and its derivative uses a fixed eigenbasis only at the
base point. The derivative is real-linear into the ambient complex matrix space. -/
theorem hasFDerivWithinAt_log {A : M} (hA : A.PosDef) :
    HasFDerivWithinAt (cfc Real.log) (logDerivative hA.isHermitian)
      {B : M | B.PosDef} A := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  have hterm (i : n) :
      (fun B : M ↦ spectralRow hA.isHermitian i * (B - A) *
        (cfc (logSlope (hA.isHermitian.eigenvalues i)) B -
         cfc (logSlope (hA.isHermitian.eigenvalues i)) A))
        =o[𝓝[{B : M | B.PosDef}] A] fun B ↦ B - A := by
    let P := spectralRow hA.isHermitian i
    let F : M → M := cfc (logSlope (hA.isHermitian.eigenvalues i))
    have hF : Tendsto F (𝓝[{B : M | B.PosDef}] A) (𝓝 (F A)) :=
      tendsto_cfc_logSlope hA (hA.eigenvalues_pos i)
    have hzero : Tendsto (fun B ↦ F B - F A) (𝓝[{B : M | B.PosDef}] A) (𝓝 0) := by
      simpa only [sub_self] using hF.sub (tendsto_const_nhds (x := F A))
    rw [isLittleO_iff]
    intro ε hε
    have hδ : 0 < ε / (‖P‖ + 1) := div_pos hε (by positivity)
    have hbnd : ∀ᶠ B in 𝓝[{B : M | B.PosDef}] A, ‖F B - F A‖ ≤ ε / (‖P‖ + 1) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hzero.eventually (Metric.closedBall_mem_nhds 0 hδ)
    have hP : ‖P‖ * (ε / (‖P‖ + 1)) ≤ ε := calc
      _ ≤ (‖P‖ + 1) * (ε / (‖P‖ + 1)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := by
        have hnonzero : ‖P‖ + 1 ≠ 0 := by positivity
        rw [mul_comm, div_mul_cancel₀ _ hnonzero]
    filter_upwards [hbnd] with B hB
    change ‖P * (B - A) * (F B - F A)‖ ≤ ε * ‖B - A‖
    calc
      _ ≤ (‖P‖ * ‖B - A‖) * ‖F B - F A‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖P‖ * ‖B - A‖) * (ε / (‖P‖ + 1)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = (‖P‖ * (ε / (‖P‖ + 1))) * ‖B - A‖ := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  have hsum := Asymptotics.IsLittleO.sum (s := Finset.univ) (fun i _ ↦ hterm i)
  apply hsum.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s := {B : M | B.PosDef}) (a := A)] with B hB
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, logDerivative_apply,
    log_sub_log hA hB]

/-- In the base matrix's eigenbasis, the derivative is entrywise multiplication by
the logarithm's divided differences. -/
theorem logDerivative_eigenbasis_entry {A : M} (hA : A.IsHermitian) (H : M) (i j : n) :
    let E := conjStarAlgAut ℂ M hA.eigenvectorUnitary
    E.symm (logDerivative hA H) i j =
      (logSlope (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * E.symm H i j := by
  let E := conjStarAlgAut ℂ M hA.eigenvectorUnitary
  change E.symm (logDerivative hA H) i j = _ * E.symm H i j
  rw [logDerivative_apply, map_sum, Matrix.sum_apply]
  simp only [map_mul, spectralRow, hA.cfc_eq, Matrix.IsHermitian.cfc]
  change (∑ k, (E.symm (E (diagonal fun l ↦ if l = k then 1 else 0)) *
    E.symm H * E.symm (E (diagonal (RCLike.ofReal ∘ logSlope (hA.eigenvalues k) ∘
      hA.eigenvalues)))) i j) = _
  simp only [StarAlgEquiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

/-- Along a differentiable curve of faithful matrices, the log derivative is the fixed
spectral derivative applied to the curve's tangent. -/
theorem hasDerivAt_log_curve {A : ℝ → M} {V : M} {t : ℝ}
    (hA : HasDerivAt A V t) (hpos : ∀ᶠ r in 𝓝 t, (A r).PosDef) :
    HasDerivAt (fun r ↦ cfc Real.log (A r))
      (logDerivative hpos.self_of_nhds.isHermitian V) t :=
  (hasFDerivWithinAt_log hpos.self_of_nhds).comp_hasDerivAt t hA hpos

end MatrixLogLoewner
