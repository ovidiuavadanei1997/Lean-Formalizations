module

public import GiantVortex.PlanarEnergyLocal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PlanarEnergyBoundary

open PlanarEnergyLocal

theorem gaussian_atBot_zero {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Tendsto (fun y : ℝ => A * Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Function.comp_def, neg_sq] using hp.comp tendsto_neg_atBot_atTop
  have he : Tendsto (fun y : ℝ => Real.exp (-c * y ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  simpa only [mul_zero] using he.const_mul A

theorem canonical_left_derivative_limits (β : Set.Ioo (0 : ℝ) 4) :
    Tendsto (fun y : ℝ => deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))
      atBot (𝓝 0) ∧
    Tendsto (fun y : ℝ => y *
      (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))) atBot (𝓝 0) := by
  obtain ⟨c, A, hc, hA, hbase⟩ := canonical_left_base_envelope β
  have hdelta (y : ℝ) (hy : y ≤ -1) :
      |deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ)| ≤
        A * Real.exp (-c * y ^ 2) := by
    have hh := hbase y hy
    rw [canonical_affine_derivative β y] at hh
    linarith only [hh, abs_nonneg ((interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit β).1 y),
      abs_nonneg ((interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y)]
  constructor
  · apply squeeze_zero_norm' (a := fun y : ℝ => A * Real.exp (-c * y ^ 2))
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      simpa only [Real.norm_eq_abs] using hdelta y hy
    · exact gaussian_atBot_zero hc A
  · obtain ⟨B, _hB, hslow⟩ :=
      GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1
        (A := A) (c := c) (d := c / 2) hA (by linarith)
    apply squeeze_zero_norm' (a := fun y : ℝ => B * Real.exp (-(c / 2) * y ^ 2))
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |y| * |deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ)| ≤
            |y| * (A * Real.exp (-c * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdelta y hy) (abs_nonneg y)
        _ ≤ Real.sqrt (1 + y ^ 2) * (A * Real.exp (-c * y ^ 2)) :=
          mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by linarith))
            (by positivity)
        _ = A * Real.sqrt (1 + y ^ 2) ^ 1 * Real.exp (-c * y ^ 2) := by ring
        _ ≤ B * Real.exp (-(c / 2) * y ^ 2) := hslow y
    · exact gaussian_atBot_zero (by linarith) B

theorem canonical_left_product_remainder (β : Set.Ioo (0 : ℝ) 4) :
    Tendsto (fun y : ℝ => (interfaceOrbit β).2 y *
      deriv (interfaceOrbit β).2 y - (β : ℝ) * y) atBot (𝓝 0) := by
  let g := fun y : ℝ => (interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y
  let delta := fun y : ℝ => deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ)
  have hg : Tendsto g atBot (𝓝 0) :=
    (canonical_solution β).2.2.2.2.2.1
  obtain ⟨hdelta, hyDelta⟩ := canonical_left_derivative_limits β
  have ht : Tendsto (fun y : ℝ =>
      -Real.sqrt (β : ℝ) * (y * delta y) -
        Real.sqrt (β : ℝ) * g y + g y * delta y) atBot (𝓝 0) := by
    simpa only [mul_zero, sub_zero, zero_sub, add_zero] using
      ((hyDelta.const_mul (-Real.sqrt (β : ℝ))).sub
        (hg.const_mul (Real.sqrt (β : ℝ)))).add (hg.mul hdelta)
  apply ht.congr' (Eventually.of_forall ?_)
  intro y
  dsimp only [g, delta]
  have hroot := congrArg (fun r : ℝ => r * y) (Real.sq_sqrt β.property.1.le)
  nlinarith only [hroot]

theorem canonical_right_product_zero (β : Set.Ioo (0 : ℝ) 4) :
    Tendsto (fun y : ℝ => (interfaceOrbit β).2 y *
      deriv (interfaceOrbit β).2 y) atTop (𝓝 0) := by
  have hΓ : Tendsto (interfaceOrbit β).2 atTop (𝓝 0) :=
    (canonical_solution β).2.2.2.2.2.2.2
  obtain ⟨c, A, hc, _hA, hbase⟩ := canonical_right_base_envelope β
  have hq : Tendsto (deriv (interfaceOrbit β).2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y : ℝ => A * Real.exp (-c * y))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      linarith only [hbase y hy, abs_nonneg (1 - (interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y), abs_nonneg (deriv (interfaceOrbit β).1 y)]
    · have he : Tendsto (fun y : ℝ => Real.exp (-c * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
      simpa only [mul_zero] using he.const_mul A
  simpa only [mul_zero] using hΓ.mul hq

theorem canonical_left_cutoff_cancellation (β : Set.Ioo (0 : ℝ) 4) :
    Tendsto (fun L : ℝ =>
      (1 / 2 : ℝ) * (interfaceOrbit β).2 (-L) * deriv (interfaceOrbit β).2 (-L) +
        ((β : ℝ) / 2) * L) atTop (𝓝 0) := by
  have ht := (canonical_left_product_remainder β).comp tendsto_neg_atTop_atBot
  have hs := ht.const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, mul_zero] using hs.congr
    (fun L : ℝ => by simp only [Function.comp_def]; ring)

end GiantVortex.PlanarEnergyBoundary

end

