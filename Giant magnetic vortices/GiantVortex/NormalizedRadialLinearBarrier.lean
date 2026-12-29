module

public import GiantVortex.RadialLinearBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The inner linear barrier normalized by the actual outer endpoint value. -/

public section
open Set
namespace GiantVortex.RadialOrigin

theorem normalized_linear_bound_of_radial_equation {f P : ℝ → ℝ} {ρ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hρ : 0 < ρ)
    (hvalue : 0 ≤ f ρ)
    (hbound : ∀ x ∈ Ioc 0 ρ, f x ≤ 1)
    (hP : ∀ x ∈ Ioc 0 ρ, 1 ≤ P x)
    (hEq : ∀ x ∈ Ioc 0 ρ,
      x ^ 2 * deriv (deriv f) x + x * deriv f x = P x * f x) :
    ∀ x ∈ Ioc 0 ρ, f x ≤ (f ρ / ρ) * x := by
  intro x hx
  by_contra h
  have hgap : 0 < f x - (f ρ / ρ) * x := sub_pos.mpr (lt_of_not_ge h)
  let ε := (f x - (f ρ / ρ) * x) * x / 2
  have hε : 0 < ε := div_pos (mul_pos hgap hx.1) (by norm_num)
  let a := min (x / 2) (ε / 2)
  have ha : 0 < a := lt_min (half_pos hx.1) (half_pos hε)
  have hax : a < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have haρ : a ≤ ρ := hax.le.trans hx.2
  have hεa : 1 ≤ ε / a := (le_div_iff₀ ha).mpr
    (by simpa only [one_mul] using (min_le_right (x / 2) (ε / 2)).trans (half_le_self hε.le))
  have hfa : f a ≤ (f ρ / ρ) * a + ε / a := (hbound a ⟨ha, haρ⟩).trans
    (hεa.trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg hvalue hρ.le) ha.le)))
  have hfb : f ρ ≤ (f ρ / ρ) * ρ + ε / ρ := by
    rw [div_mul_cancel₀ _ hρ.ne']
    exact le_add_of_nonneg_right (div_nonneg hε.le hρ.le)
  have hcomp := linear_barrier_comparison hf ha (div_nonneg hvalue hρ.le) hε.le hfa hfb
    (fun r hr => hP r ⟨ha.trans hr.1, hr.2.le⟩)
    (fun r hr => hEq r ⟨ha.trans hr.1, hr.2.le⟩) x ⟨hax.le, hx.2⟩
  have he : ε / x = (f x - (f ρ / ρ) * x) / 2 := by
    dsimp [ε]
    field_simp [hx.1.ne', hρ.ne']
  rw [he] at hcomp
  linarith only [hgap, hcomp]

end GiantVortex.RadialOrigin
end
