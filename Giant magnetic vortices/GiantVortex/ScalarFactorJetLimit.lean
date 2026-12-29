module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reconstructing an actual scalar derivative from a nonzero model and
its normalized factor, and passing to a limit on possibly varying domains. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarFactorJetLimit

theorem derivative_from_factor {d D : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hd : DifferentiableWithinAt ℝ d s x) (hD : DifferentiableWithinAt ℝ D s x)
    (hD0 : D x ≠ 0) :
    derivWithin d s x = derivWithin D s x * (d x / D x) +
      D x * derivWithin (fun y => d y / D y) s x := by
  rw [derivWithin_fun_div hd hD hD0]
  field_simp
  ring

theorem derivative_tendsto_of_factors {ι : Type*} {l : Filter ι}
    {d D : ι → ℝ → ℝ} {u Q : ℝ → ℝ} {s : ι → Set ℝ} {s₀ : Set ℝ} {x : ℝ}
    (hu : DifferentiableWithinAt ℝ u s₀ x) (hQ : DifferentiableWithinAt ℝ Q s₀ x)
    (hQ0 : Q x ≠ 0)
    (hdata : ∀ᶠ i in l, DifferentiableWithinAt ℝ (d i) (s i) x ∧
      DifferentiableWithinAt ℝ (D i) (s i) x ∧ D i x ≠ 0)
    (hDlim : Tendsto (fun i => D i x) l (𝓝 (Q x)))
    (hDplim : Tendsto (fun i => derivWithin (D i) (s i) x) l (𝓝 (derivWithin Q s₀ x)))
    (hflim : Tendsto (fun i => d i x / D i x) l (𝓝 (u x / Q x)))
    (hfplim : Tendsto (fun i => derivWithin (fun y => d i y / D i y) (s i) x) l
      (𝓝 (derivWithin (fun y => u y / Q y) s₀ x))) :
    Tendsto (fun i => derivWithin (d i) (s i) x) l (𝓝 (derivWithin u s₀ x)) := by
  have ht := (hDplim.mul hflim).add (hDlim.mul hfplim)
  rw [← derivative_from_factor hu hQ hQ0] at ht
  apply ht.congr'
  filter_upwards [hdata] with i hi
  exact (derivative_from_factor hi.1 hi.2.1 hi.2.2).symm

end GiantVortex.ScalarFactorJetLimit
end
