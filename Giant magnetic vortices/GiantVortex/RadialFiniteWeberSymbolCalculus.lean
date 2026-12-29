module

public import GiantVortex.RadialFiniteWeberDifferentiation
public import GiantVortex.RadialFiniteWeberPotential
public import GiantVortex.RadialFiniteWeberCancellation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Closed-domain calculus for the literal positive radial square-root symbol. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

theorem positive_symbol_contDiffOn {s : Set ℝ} {Γ : ℝ → ℝ} {β R : ℝ}
    (hΓ : ContDiffOn ℝ 2 Γ s) (hR : ∀ η ∈ s, R - η ≠ 0)
    (hq : ∀ η ∈ s, 0 < Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2)) :
    ContDiffOn ℝ 2 (fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))) s := by
  have hr : ContDiffOn ℝ 2 (fun η : ℝ => R - η) s := contDiffOn_const.sub contDiffOn_id
  have hd : ∀ η ∈ s, (4 : ℝ) * (R - η) ^ 2 ≠ 0 := fun η hη => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hR η hη))
  exact (((hΓ.pow 2).sub contDiffOn_const).sub (contDiffOn_const.div (contDiffOn_const.mul (hr.pow 2)) hd)).sqrt (fun η hη => (hq η hη).ne')

theorem radial_symbol_first_relation {s : Set ℝ} {p Γ : ℝ → ℝ} {β R x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (hR : ∀ η ∈ s, R - η ≠ 0)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hx : x ∈ s) :
    p x * derivWithin p s x = Γ x * derivWithin Γ s x - 1 / (4 * (R - x) ^ 3) := by
  have hpd := ((hp.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hΓd := ((hΓ.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have h := first_square_relation hx (hs x hx) hpd hΓd (potential_hasDerivAt β R x (hR x hx)).hasDerivWithinAt (fun η hη => by simpa only [sub_add_eq_sub_sub] using heq η hη)
  convert h using 1
  field_simp [hR x hx]
  ring

theorem radial_symbol_second_relation {s : Set ℝ} {p Γ : ℝ → ℝ} {β R x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (hR : ∀ η ∈ s, R - η ≠ 0)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hx : x ∈ s) :
    p x * derivWithin (derivWithin p s) s x + (derivWithin p s x) ^ 2 =
      (derivWithin Γ s x) ^ 2 + Γ x * derivWithin (derivWithin Γ s) s x -
        3 / (4 * (R - x) ^ 4) := by
  have hpd : ∀ η ∈ s, HasDerivWithinAt p (derivWithin p s η) s η := fun η hη => ((hp.differentiableOn (by norm_num)) η hη).hasDerivWithinAt
  have hΓd : ∀ η ∈ s, HasDerivWithinAt Γ (derivWithin Γ s η) s η := fun η hη => ((hΓ.differentiableOn (by norm_num)) η hη).hasDerivWithinAt
  have hp₁ : ContDiffOn ℝ 1 (derivWithin p s) s := hp.derivWithin hs (by norm_num)
  have hΓ₁ : ContDiffOn ℝ 1 (derivWithin Γ s) s := hΓ.derivWithin hs (by norm_num)
  have hfirst : ∀ η ∈ s, p η * derivWithin p s η = Γ η * derivWithin Γ s η - (1 / (2 * (R - η) ^ 3)) / 2 := fun η hη => first_square_relation hη (hs η hη) (hpd η hη) (hΓd η hη) (potential_hasDerivAt β R η (hR η hη)).hasDerivWithinAt (fun y hy => by simpa only [sub_add_eq_sub_sub] using heq y hy)
  have h := second_square_relation hx (hs x hx) (hpd x hx) (hp₁.differentiableOn_one x hx).hasDerivWithinAt (hΓd x hx) (hΓ₁.differentiableOn_one x hx).hasDerivWithinAt (potential_first_hasDerivAt R x (hR x hx)).hasDerivWithinAt rfl rfl hfirst
  convert h using 1
  field_simp [hR x hx]
  ring

theorem radial_symbol_second_deriv {s : Set ℝ} {p Γ : ℝ → ℝ} {β R x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (hR : ∀ η ∈ s, R - η ≠ 0)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hx : x ∈ s) (hpx : p x ≠ 0) :
    derivWithin (derivWithin p s) s x =
      Γ x * derivWithin (derivWithin Γ s) s x / p x -
      (β + 1 / (4 * (R - x) ^ 2)) * (derivWithin Γ s x) ^ 2 / (p x) ^ 3 +
      Γ x * derivWithin Γ s x / (2 * (R - x) ^ 3 * (p x) ^ 3) -
      1 / (16 * (R - x) ^ 6 * (p x) ^ 3) -
      3 / (4 * (R - x) ^ 4 * p x) := by
  exact second_symbol_cancellation (hR x hx) hpx (heq x hx) (radial_symbol_first_relation hs hp hΓ hR heq hx) (radial_symbol_second_relation hs hp hΓ hR heq hx)

end GiantVortex.RadialFiniteWeber
end
