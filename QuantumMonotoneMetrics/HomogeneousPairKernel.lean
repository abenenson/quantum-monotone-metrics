/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import QuantumMonotoneMetrics.PairCoefficientScaling

/-!
# Homogeneous kernel for off-diagonal pair coefficients

Normalize any two positive masses to a faithful binary state and divide its unit-pair
coefficient by the original total mass. The resulting kernel agrees with the metric on
each marked pair of a faithful diagonal state. Its symmetry and homogeneity give a
positive, normalized scalar response with reciprocal symmetry.

## Main results

* `pairKernel_scale` gives the degree `-1` scaling law on the positive quadrant.
* `metric_pair_eq_pairKernel` identifies the kernel in the bilinear form on each marked pair.
* `pairKernel_eq_pairResponse` gives the kernel in terms of the ratio of the two masses.
-/

noncomputable section

namespace PetzHomogeneousPairKernel

open CencovPetz (Simplex)
open QuantumMonotoneMetrics PetzUnitaryCovariance PetzFaithfulSpectators
open PetzFlagPairSplitting PetzPairCoefficientScaling

private def normalizedPair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : Simplex (Fin 2) :=
  binarySimplex (x / (x + y)) (div_pos hx (add_pos hx hy))
    ((div_lt_one (add_pos hx hy)).mpr (lt_add_of_pos_right x hy))

private theorem normalizedPair_zero (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (normalizedPair x y hx hy).p 0 = x / (x + y) := rfl

private theorem normalizedPair_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (normalizedPair x y hx hy).p 1 = y / (x + y) := by
  change 1 - x / (x + y) = y / (x + y)
  field_simp [(add_pos hx hy).ne']
  ring

private theorem binaryPair_ne : (0 : Fin 2) ≠ 1 := by decide

/-- The kernel normalized to equal the squared length of a unit pair tangent. -/
def pairKernel (G : MonotoneMetricFamily) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : ℝ :=
  pairCoefficient G (normalizedPair x y hx hy) binaryPair_ne / (x + y)

/-- The kernel is strictly positive for all positive masses. -/
theorem pairKernel_pos (G : MonotoneMetricFamily) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < pairKernel G x y hx hy :=
  div_pos (metric_pair_pos G (normalizedPair x y hx hy) binaryPair_ne) (add_pos hx hy)

/-- Scaling the two masses by any positive real scales the kernel by its reciprocal. -/
theorem pairKernel_scale (G : MonotoneMetricFamily) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (t : ℝ) (ht : 0 < t) :
    pairKernel G (t * x) (t * y) (mul_pos ht hx) (mul_pos ht hy) =
      pairKernel G x y hx hy / t := by
  have hratio : t * x / (t * x + t * y) = x / (x + y) := by
    rw [← mul_add, mul_div_mul_left _ _ ht.ne']
  have hpair : normalizedPair (t * x) (t * y) (mul_pos ht hx) (mul_pos ht hy) =
      normalizedPair x y hx hy := by
    unfold normalizedPair
    congr 1
  simp only [pairKernel, hpair, ← mul_add, div_mul_eq_div_div_swap]

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The unit-pair coefficient equals the kernel at its marked probabilities. -/
theorem pairCoefficient_eq_pairKernel (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) :
    pairCoefficient G p hij = pairKernel G (p.p i) (p.p j) (p.pos i) (p.pos j) := by
  have hsum := add_pos (p.pos i) (p.pos j)
  have htail : 0 ≤ tailMass i j p := Finset.sum_nonneg (fun a _ ↦ (p.pos a.val).le)
  rw [tailMass_eq hij] at htail
  unfold pairKernel
  refine pairCoefficient_eq_div_of_scaled G _ p binaryPair_ne hij hsum (by linarith) ?_ ?_
  · rw [normalizedPair_zero, ← mul_div_assoc, mul_div_cancel_left₀ _ hsum.ne']
  · rw [normalizedPair_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hsum.ne']

/-- On each marked pair the metric is the kernel times the Euclidean pairing of its entries. -/
theorem metric_pair_eq_pairKernel (G : MonotoneMetricFamily) (p : Simplex α)
    {i j : α} (hij : i ≠ j) (z w : ℂ) :
    G.g (diagonalFaithful p) (pairTangent hij z) (pairTangent hij w) =
      pairKernel G (p.p i) (p.p j) (p.pos i) (p.pos j) *
        (z.re * w.re + z.im * w.im) := by
  rw [metric_pair]
  change pairCoefficient G p hij * _ = _
  rw [pairCoefficient_eq_pairKernel]

/-- Reversing the two masses preserves the kernel. -/
theorem pairKernel_swap (G : MonotoneMetricFamily) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairKernel G x y hx hy = pairKernel G y x hy hx := by
  have h := pairCoefficient_eq_pairKernel G (normalizedPair x y hx hy) binaryPair_ne
  have hswap := pairCoefficient_eq_pairKernel G (normalizedPair x y hx hy) binaryPair_ne.symm
  simp only [normalizedPair_zero, normalizedPair_one] at h hswap
  unfold pairCoefficient at h hswap
  have htan : pairTangent binaryPair_ne.symm (1 : ℂ) = pairTangent binaryPair_ne 1 := by
    simpa only [star_one] using pairTangent_swap binaryPair_ne (1 : ℂ)
  rw [htan] at hswap
  have hpos := add_pos hx hy
  have hscale := pairKernel_scale G x y hx hy (1 / (x + y)) (one_div_pos.mpr hpos)
  have hscaleSwap := pairKernel_scale G y x hy hx (1 / (x + y)) (one_div_pos.mpr hpos)
  simp only [one_div_mul_eq_div] at hscale hscaleSwap
  exact (div_left_inj' (one_div_ne_zero hpos.ne')).mp
    (hscale.symm.trans (h.symm.trans (hswap.trans hscaleSwap)))

/-- The positive one-variable response normalized at the unit ratio. -/
def pairResponse (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) : ℝ :=
  pairKernel G 1 1 zero_lt_one zero_lt_one / pairKernel G t 1 ht zero_lt_one

/-- The response is strictly positive at every positive ratio. -/
theorem pairResponse_pos (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) :
    0 < pairResponse G t ht :=
  div_pos (pairKernel_pos G 1 1 zero_lt_one zero_lt_one) (pairKernel_pos G t 1 ht zero_lt_one)

/-- The response at one is normalized to one. -/
@[simp] theorem pairResponse_one (G : MonotoneMetricFamily) :
    pairResponse G 1 zero_lt_one = 1 :=
  div_self (pairKernel_pos G 1 1 zero_lt_one zero_lt_one).ne'

/-- The response at a ratio is the ratio times the response at its reciprocal. -/
theorem pairResponse_reciprocal (G : MonotoneMetricFamily) (t : ℝ) (ht : 0 < t) :
    pairResponse G t ht = t * pairResponse G (1 / t) (one_div_pos.mpr ht) := by
  have hswap := pairKernel_swap G 1 t zero_lt_one ht
  have hscale := pairKernel_scale G (1 / t) 1 (one_div_pos.mpr ht) zero_lt_one t ht
  simp only [mul_one, mul_one_div_cancel ht.ne'] at hscale
  unfold pairResponse
  rw [← hswap, hscale, div_div_eq_mul_div]
  ring

/-- The kernel depends on the masses through the second mass and the response at their ratio. -/
theorem pairKernel_eq_pairResponse (G : MonotoneMetricFamily) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairKernel G x y hx hy =
      pairKernel G 1 1 zero_lt_one zero_lt_one / (y * pairResponse G (x / y) (div_pos hx hy)) := by
  have hscale := pairKernel_scale G (x / y) 1 (div_pos hx hy) zero_lt_one y hy
  simp only [mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hy.ne'] at hscale
  rw [hscale, pairResponse, div_mul_eq_div_div_swap, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (pairKernel_pos G 1 1 zero_lt_one zero_lt_one).ne']

end PetzHomogeneousPairKernel
