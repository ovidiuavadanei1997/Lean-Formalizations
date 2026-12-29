module

public import GiantVortex.RadialPowerOriginCalculus
import Mathlib.Tactic.Linarith

/-! Normalized real-power comparison at a regular-singular origin. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem power_barrier_comparison {f P : ℝ → ℝ} {a b C ε σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (ha : 0 < a) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfa : f a ≤ C * a ^ σ + ε * a ^ (-σ))
    (hfb : f b ≤ C * b ^ σ + ε * b ^ (-σ))
    (hP : ∀ x ∈ Ioo a b, σ ^ 2 ≤ P x)
    (hEq : ∀ x ∈ Ioo a b,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Icc a b, f x ≤ C * x ^ σ + ε * x ^ (-σ) := by
  have hc : ContinuousOn (fun x => f x - (C * x ^ σ + ε * x ^ (-σ))) (Icc a b) :=
    (hf.continuousOn.mono fun _ hx => ha.trans_le hx.1).sub
      (fun x hx => (power_barrier_hasDerivAt C ε σ x
        (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
  suffices hop : ∀ x ∈ Ioo a b,
      0 ≤ x ^ 2 * deriv (deriv (fun r => f r - (C * r ^ σ + ε * r ^ (-σ)))) x +
        x * deriv (fun r => f r - (C * r ^ σ + ε * r ^ (-σ))) x -
        P x * (f x - (C * x ^ σ + ε * x ^ (-σ))) by
    exact fun x hx => sub_nonpos.mp
      (radial_maximum_principle hc (sub_nonpos.mpr hfa) (sub_nonpos.mpr hfb)
        (fun x hx => (sq_pos_of_pos hσ).trans_le (hP x hx)) hop x hx)
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  rw [second_deriv_sub_on_positive hf
    (fun r hr => (power_barrier_hasDerivAt C ε σ r hr).differentiableAt)
    hx0 (power_barrier_deriv_hasDerivAt C ε σ x hx0).differentiableAt,
    (power_barrier_deriv_hasDerivAt C ε σ x hx0).deriv,
    deriv_fun_sub ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx0)) (power_barrier_hasDerivAt C ε σ x hx0).differentiableAt,
    (power_barrier_hasDerivAt C ε σ x hx0).deriv]
  have hp := mul_nonneg (sub_nonneg.mpr (hP x hx))
    (add_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hx0 σ).le)
      (mul_nonneg hε (Real.rpow_pos_of_pos hx0 (-σ)).le))
  nlinarith only [hEq x hx, power_barrier_radial_operator C ε σ x hx0, hp]

theorem normalized_power_bound_of_radial_equation {f P : ℝ → ℝ} {ρ σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hρ : 0 < ρ) (hσ : 1 ≤ σ)
    (hvalue : 0 ≤ f ρ)
    (hbound : ∀ x ∈ Ioc 0 ρ, f x ≤ 1)
    (hP : ∀ x ∈ Ioc 0 ρ, σ ^ 2 ≤ P x)
    (hEq : ∀ x ∈ Ioc 0 ρ,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Ioc 0 ρ, f x ≤ (f ρ / ρ ^ σ) * x ^ σ := by
  intro x hx
  by_contra h
  have hgap : 0 < f x - (f ρ / ρ ^ σ) * x ^ σ := sub_pos.mpr (lt_of_not_ge h)
  let ε := (f x - (f ρ / ρ ^ σ) * x ^ σ) * x ^ σ / 2
  have hε : 0 < ε := div_pos (mul_pos hgap (Real.rpow_pos_of_pos hx.1 σ)) (by norm_num)
  let a := min (x / 2) (min 1 (ε / 2))
  have ha : 0 < a := lt_min (half_pos hx.1) (lt_min zero_lt_one (half_pos hε))
  have hax : a < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have haρ : a ≤ ρ := hax.le.trans hx.2
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have haPow : a ^ σ ≤ a := Real.rpow_le_self_of_le_one ha.le ha1 hσ
  have hεa : 1 ≤ ε / a ^ σ := (le_div_iff₀ (Real.rpow_pos_of_pos ha σ)).mpr
    (by simpa only [one_mul] using haPow.trans (haε.trans (half_le_self hε.le)))
  have hC : 0 ≤ f ρ / ρ ^ σ := div_nonneg hvalue (Real.rpow_pos_of_pos hρ σ).le
  have hfa : f a ≤ (f ρ / ρ ^ σ) * a ^ σ + ε * a ^ (-σ) := by
    simpa only [Real.rpow_neg ha.le, div_eq_mul_inv] using
      (hbound a ⟨ha, haρ⟩).trans
        (hεa.trans (le_add_of_nonneg_left
          (mul_nonneg hC (Real.rpow_pos_of_pos ha σ).le)))
  have hfb : f ρ ≤ (f ρ / ρ ^ σ) * ρ ^ σ + ε * ρ ^ (-σ) := by
    simpa only [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ σ).ne'] using
      (le_add_of_nonneg_right (a := f ρ)
        (mul_nonneg hε.le (Real.rpow_pos_of_pos hρ (-σ)).le))
  have hcomp := power_barrier_comparison hf ha (zero_lt_one.trans_le hσ) hC hε.le hfa hfb
    (fun r hr => hP r ⟨ha.trans hr.1, hr.2.le⟩)
    (fun r hr => hEq r ⟨ha.trans hr.1, hr.2.le⟩) x ⟨hax.le, hx.2⟩
  have he : ε * x ^ (-σ) = (f x - (f ρ / ρ ^ σ) * x ^ σ) / 2 := by
    simp only [ε, Real.rpow_neg hx.1.le, div_mul_eq_mul_div, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hx.1 σ).ne', mul_one]
  rw [he] at hcomp
  linarith only [hgap, hcomp]

end GiantVortex.RadialOrigin
end
