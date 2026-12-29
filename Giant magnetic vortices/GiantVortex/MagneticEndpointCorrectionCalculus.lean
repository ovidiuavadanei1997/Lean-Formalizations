module

public import GiantVortex.IntervalJetCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Literal homogeneous magnetic correction and its endpoint jets. -/

public section
open Set
namespace GiantVortex.MagneticEndpointCorrection
theorem profile_hasDerivAt {R A B x : ℝ} (hu : R - x ≠ 0) :
    HasDerivAt (fun t => A * (R - t) + B / (R - t))
      (-A + B / (R - x) ^ (2 : ℕ)) x := by
  have h := (((hasDerivAt_id x).const_sub R).const_mul A).fun_add
    ((hasDerivAt_const x B).fun_div ((hasDerivAt_id x).const_sub R) hu)
  simpa only [id_eq, mul_neg, mul_one, zero_mul, sub_neg_eq_add, zero_add] using h

theorem profileJet_hasDerivAt {R A B x : ℝ} (hu : R - x ≠ 0) :
    HasDerivAt (fun t => -A + B / (R - t) ^ (2 : ℕ))
      (2 * B / (R - x) ^ (3 : ℕ)) x := by
  have h := ((hasDerivAt_const x B).fun_div
    (((hasDerivAt_id x).const_sub R).pow 2) (pow_ne_zero 2 hu)).const_add (-A)
  apply h.congr_deriv
  dsimp
  field_simp [hu]
  ring

theorem homogeneous_equation {A B u : ℝ} (hu : u ≠ 0) :
    2 * B / u ^ (3 : ℕ) =
      (-A + B / u ^ (2 : ℕ)) / u + (A * u + B / u) / u ^ (2 : ℕ) := by
  field_simp [hu]
  ring

theorem endpoint_values {v α γ : ℝ} (hv : v ≠ 0) :
    ((α / v - γ) / 2) * v + ((v * α + v ^ (2 : ℕ) * γ) / 2) / v = α ∧
      -((α / v - γ) / 2) + ((v * α + v ^ (2 : ℕ) * γ) / 2) / v ^ (2 : ℕ) = γ := by
  constructor
  · field_simp [hv]
    ring
  · field_simp [hv]
    ring

end GiantVortex.MagneticEndpointCorrection
end
