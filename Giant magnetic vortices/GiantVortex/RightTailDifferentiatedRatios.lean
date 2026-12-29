module

public import GiantVortex.RightTailRatioLimits
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailDifferentiatedRatios

/-- Actual additive remainder jets imply every actual differentiated-profile
ratio, including order zero, for the same nonzero leading coefficient. -/
theorem all_ratios_of_additive_jet_bounds {f : ℝ → ℝ} {A mu kappa Y : ℝ}
    (hf : ContDiff ℝ ∞ f) (hA : A ≠ 0) (hmu : mu ≠ 0) (hkappa : 0 < kappa)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, Y ≤ y →
      |iteratedDeriv k (fun t => f t - A * Real.exp (-mu * t)) y| ≤
        C * Real.exp (-(mu + kappa) * y)) :
    ∀ k : ℕ, Tendsto
      (fun y => iteratedDeriv k f y / ((-mu) ^ k * A * Real.exp (-mu * y)))
      atTop (nhds 1) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => A * Real.exp (-mu * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  intro k
  obtain ⟨C, _hC, hb⟩ := hbound k
  apply RightTailRatioLimits.tendsto_ratio_one_of_additive_exp_bound
    (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hmu)) hA) hkappa
  intro y hy
  have hid : iteratedDeriv k (fun t => f t - A * Real.exp (-mu * t)) y =
      iteratedDeriv k f y - ((-mu) ^ k * A) * Real.exp (-mu * y) := by
    rw [iteratedDeriv_fun_sub ((contDiff_infty.mp hf k).contDiffAt)
      ((contDiff_infty.mp he k).contDiffAt), iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul]
    ring
  rw [← hid]
  exact hb y hy

end GiantVortex.RightTailDifferentiatedRatios

end
