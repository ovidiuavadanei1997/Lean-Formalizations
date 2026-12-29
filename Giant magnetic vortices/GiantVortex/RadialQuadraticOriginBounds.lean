module

public import GiantVortex.RadialQuadraticOriginCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Quadratic comparison for a regular-singular scalar equation near the origin. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem quadratic_barrier_comparison {f P : ℝ → ℝ} {a b C ε : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (ha : 0 < a) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfa : f a ≤ C * a ^ 2 + ε / a ^ 2)
    (hfb : f b ≤ C * b ^ 2 + ε / b ^ 2)
    (hP : ∀ x ∈ Ioo a b, 4 ≤ P x)
    (hEq : ∀ x ∈ Ioo a b,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Icc a b, f x ≤ C * x ^ 2 + ε / x ^ 2 := by
  have hnz : ∀ x ∈ Icc a b, x ^ 2 ≠ 0 := fun _ hx => pow_ne_zero 2 (ne_of_gt (ha.trans_le hx.1))
  have hc : ContinuousOn (fun x => f x - (C * x ^ 2 + ε / x ^ 2)) (Icc a b) :=
    (hf.continuousOn.mono fun _ hx => ha.trans_le hx.1).sub
      ((continuousOn_const.mul (continuousOn_id.pow 2)).add
        (continuousOn_const.div (continuousOn_id.pow 2) hnz))
  suffices hop : ∀ x ∈ Ioo a b,
      0 ≤ x ^ 2 * deriv (deriv (fun r => f r - (C * r ^ 2 + ε / r ^ 2))) x +
        x * deriv (fun r => f r - (C * r ^ 2 + ε / r ^ 2)) x -
        P x * (f x - (C * x ^ 2 + ε / x ^ 2)) by
    exact fun x hx => sub_nonpos.mp
      (radial_maximum_principle hc (sub_nonpos.mpr hfa) (sub_nonpos.mpr hfb)
        (fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (hP x hx)) hop x hx)
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hd := quadratic_barrier_hasDerivAt C ε x hx0.ne'
  have hdd := quadratic_barrier_deriv_hasDerivAt C ε x hx0.ne'
  rw [second_deriv_sub_on_positive hf
    (fun r hr => (quadratic_barrier_hasDerivAt C ε r (ne_of_gt hr)).differentiableAt)
    hx0 hdd.differentiableAt, hdd.deriv,
    deriv_fun_sub ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx0)) hd.differentiableAt, hd.deriv]
  have hb := quadratic_barrier_radial_operator C ε x hx0.ne'
  have hp := mul_nonneg (sub_nonneg.mpr (hP x hx))
    (add_nonneg (mul_nonneg hC (sq_nonneg x)) (div_nonneg hε (sq_nonneg x)))
  nlinarith only [hEq x hx, hb, hp]

theorem normalized_quadratic_bound_of_radial_equation {f P : ℝ → ℝ} {ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hρ : 0 < ρ)
    (hvalue : 0 ≤ f ρ)
    (hbound : ∀ x ∈ Ioc 0 ρ, f x ≤ 1)
    (hP : ∀ x ∈ Ioc 0 ρ, 4 ≤ P x)
    (hEq : ∀ x ∈ Ioc 0 ρ,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Ioc 0 ρ, f x ≤ (f ρ / ρ ^ 2) * x ^ 2 := by
  intro x hx
  by_contra h
  have hgap : 0 < f x - (f ρ / ρ ^ 2) * x ^ 2 := sub_pos.mpr (lt_of_not_ge h)
  let ε := (f x - (f ρ / ρ ^ 2) * x ^ 2) * x ^ 2 / 2
  have hε : 0 < ε := div_pos (mul_pos hgap (sq_pos_of_pos hx.1)) (by norm_num)
  let a := min (x / 2) (min 1 (ε / 2))
  have ha : 0 < a := lt_min (half_pos hx.1) (lt_min zero_lt_one (half_pos hε))
  have hax : a < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have haρ : a ≤ ρ := hax.le.trans hx.2
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have haSq : a ^ 2 ≤ a := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hεa : 1 ≤ ε / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    (by simpa only [one_mul] using haSq.trans (haε.trans (half_le_self hε.le)))
  have hC : 0 ≤ f ρ / ρ ^ 2 := div_nonneg hvalue (sq_nonneg ρ)
  have hfa : f a ≤ (f ρ / ρ ^ 2) * a ^ 2 + ε / a ^ 2 :=
    (hbound a ⟨ha, haρ⟩).trans
      (hεa.trans (le_add_of_nonneg_left (mul_nonneg hC (sq_nonneg a))))
  have hfb : f ρ ≤ (f ρ / ρ ^ 2) * ρ ^ 2 + ε / ρ ^ 2 := by
    simpa only [div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')] using
      (le_add_of_nonneg_right (a := f ρ) (div_nonneg hε.le (sq_nonneg ρ)))
  have hcomp := quadratic_barrier_comparison hf ha hC hε.le hfa hfb
    (fun r hr => hP r ⟨ha.trans hr.1, hr.2.le⟩)
    (fun r hr => hEq r ⟨ha.trans hr.1, hr.2.le⟩) x ⟨hax.le, hx.2⟩
  have he : ε / x ^ 2 = (f x - (f ρ / ρ ^ 2) * x ^ 2) / 2 := by
    dsimp only [ε]
    field_simp [hx.1.ne', hρ.ne']
  rw [he] at hcomp
  linarith only [hgap, hcomp]

theorem hasDerivWithinAt_zero_of_quadratic_bound {f : ℝ → ℝ} {C ρ : ℝ}
    (hf0 : f 0 = 0) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ Ioc 0 ρ, |f x| ≤ C * x ^ 2) :
    HasDerivWithinAt f 0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have ht : Tendsto (fun x : ℝ => C * x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      Filter.Tendsto.const_mul (f := fun x : ℝ => x) (x := 𝓝[>] 0) (a := 0) C
        (nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT hρ] with x hx
  rw [Real.norm_eq_abs, slope_def_field, hf0, sub_zero, sub_zero, abs_div, abs_of_pos hx.1]
  exact (div_le_iff₀ hx.1).mpr (by simpa only [pow_two, mul_assoc] using hbound x hx)

theorem hasDerivWithinAt_zero_of_radial_quadratic_comparison
    {f P : ℝ → ℝ} {ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hρ : 0 < ρ) (hf0 : f 0 = 0)
    (hcap : ∀ x ∈ Ioc 0 ρ, 0 ≤ f x ∧ f x ≤ 1)
    (hP : ∀ x ∈ Ioc 0 ρ, 4 ≤ P x)
    (hEq : ∀ x ∈ Ioc 0 ρ,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    HasDerivWithinAt f 0 (Ici 0) 0 := by
  have hquad := normalized_quadratic_bound_of_radial_equation hf hρ
    (hcap ρ ⟨hρ, le_rfl⟩).1 (fun x hx => (hcap x hx).2) hP hEq
  apply hasDerivWithinAt_zero_of_quadratic_bound hf0 hρ
    (C := f ρ / ρ ^ 2)
  intro x hx
  simpa only [abs_of_nonneg (hcap x hx).1] using hquad x hx

end GiantVortex.RadialOrigin
end
