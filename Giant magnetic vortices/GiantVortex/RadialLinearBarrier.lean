module

public import GiantVortex.RadialMaximumPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Regular-singular comparison with the barrier `C r + ε / r`. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem linear_barrier_hasDerivAt (C ε x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r => C * r + ε / r) (C - ε / x ^ 2) x := by
  convert ((hasDerivAt_id' x).const_mul C).add
    ((hasDerivAt_const x ε).div (hasDerivAt_id' x) hx) using 1
  ring

theorem linear_barrier_deriv_hasDerivAt (C ε x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun r => C * r + ε / r)) (2 * ε / x ^ 3) x := by
  have heq : deriv (fun r => C * r + ε / r) =ᶠ[𝓝 x]
      (fun r => C - ε / r ^ 2) := by
    filter_upwards [eventually_ne_nhds hx] with r hr
    exact (linear_barrier_hasDerivAt C ε r hr).deriv
  apply HasDerivAt.congr_of_eventuallyEq (h₁ := heq)
  convert (hasDerivAt_const x C).fun_sub
    ((hasDerivAt_const x ε).fun_div ((hasDerivAt_id' x).fun_pow 2) (pow_ne_zero 2 hx)) using 1
  field_simp
  ring

theorem second_deriv_sub_on_positive {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hg : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g x)
    {x : ℝ} (hx : 0 < x) (hgg : DifferentiableAt ℝ (deriv g) x) :
    deriv (deriv (fun r => f r - g r)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have heq : deriv (fun r => f r - g r) =ᶠ[𝓝 x]
      (fun r => deriv f r - deriv g r) := by
    filter_upwards [Ioi_mem_nhds hx] with r hr
    exact deriv_fun_sub
      ((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)) (hg r hr)
  exact heq.deriv_eq.trans (deriv_fun_sub
    ((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hx)) hgg)

theorem linear_barrier_comparison {f P : ℝ → ℝ} {a b C ε : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (ha : 0 < a) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfa : f a ≤ C * a + ε / a) (hfb : f b ≤ C * b + ε / b)
    (hP : ∀ x ∈ Ioo a b, 1 ≤ P x)
    (hEq : ∀ x ∈ Ioo a b,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Icc a b, f x ≤ C * x + ε / x := by
  have hnz : ∀ x ∈ Icc a b, x ≠ 0 := fun _ hx => ne_of_gt (ha.trans_le hx.1)
  have hc : ContinuousOn (fun x => f x - (C * x + ε / x)) (Icc a b) :=
    (hf.continuousOn.mono fun _ hx => ha.trans_le hx.1).sub
      ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.div continuousOn_id hnz))
  have hop : ∀ x ∈ Ioo a b,
      0 ≤ x ^ 2 * deriv (deriv (fun r => f r - (C * r + ε / r))) x +
        x * deriv (fun r => f r - (C * r + ε / r)) x -
        P x * (f x - (C * x + ε / x)) := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have hd := linear_barrier_hasDerivAt C ε x hx0.ne'
    have hdd := linear_barrier_deriv_hasDerivAt C ε x hx0.ne'
    rw [second_deriv_sub_on_positive hf
      (fun r hr => (linear_barrier_hasDerivAt C ε r (ne_of_gt hr)).differentiableAt)
      hx0 hdd.differentiableAt, hdd.deriv,
      deriv_fun_sub ((hf.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hx0)) hd.differentiableAt, hd.deriv]
    have hb : x ^ 2 * (2 * ε / x ^ 3) + x * (C - ε / x ^ 2) = C * x + ε / x := by
      field_simp
      ring
    have hp := mul_nonneg (sub_nonneg.mpr (hP x hx))
      (add_nonneg (mul_nonneg hC hx0.le) (div_nonneg hε hx0.le))
    nlinarith only [hEq x hx, hb, hp]
  exact fun x hx => sub_nonpos.mp
    (radial_maximum_principle hc (sub_nonpos.mpr hfa) (sub_nonpos.mpr hfb)
      (fun x hx => lt_of_lt_of_le zero_lt_one (hP x hx)) hop x hx)

theorem linear_bound_of_radial_equation {f P : ℝ → ℝ} {ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ Ioc 0 ρ, f x ≤ 1)
    (hP : ∀ x ∈ Ioc 0 ρ, 1 ≤ P x)
    (hEq : ∀ x ∈ Ioc 0 ρ,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Ioc 0 ρ, f x ≤ ρ⁻¹ * x := by
  intro x hx
  by_contra h
  have hgap : 0 < f x - ρ⁻¹ * x := sub_pos.mpr (lt_of_not_ge h)
  let ε := (f x - ρ⁻¹ * x) * x / 2
  have hε : 0 < ε := div_pos (mul_pos hgap hx.1) (by norm_num)
  let a := min (x / 2) (ε / 2)
  have ha : 0 < a := lt_min (half_pos hx.1) (half_pos hε)
  have hax : a < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have haρ : a ≤ ρ := hax.le.trans hx.2
  have hεa : 1 ≤ ε / a := (le_div_iff₀ ha).mpr
    (by simpa only [one_mul] using (min_le_right (x / 2) (ε / 2)).trans (half_le_self hε.le))
  have hfa : f a ≤ ρ⁻¹ * a + ε / a := (hbound a ⟨ha, haρ⟩).trans
    (hεa.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hρ.le) ha.le)))
  have hfb : f ρ ≤ ρ⁻¹ * ρ + ε / ρ := by
    rw [inv_mul_cancel₀ hρ.ne']
    exact (hbound ρ ⟨hρ, le_rfl⟩).trans (le_add_of_nonneg_right (div_nonneg hε.le hρ.le))
  have hcomp := linear_barrier_comparison hf ha (inv_nonneg.mpr hρ.le) hε.le hfa hfb
    (fun r hr => hP r ⟨ha.trans hr.1, hr.2.le⟩)
    (fun r hr => hEq r ⟨ha.trans hr.1, hr.2.le⟩) x ⟨hax.le, hx.2⟩
  have he : ε / x = (f x - ρ⁻¹ * x) / 2 := by
    dsimp [ε]
    field_simp [hx.1.ne', hρ.ne']
  rw [he] at hcomp
  linarith only [hgap, hcomp]

end GiantVortex.RadialOrigin
end
