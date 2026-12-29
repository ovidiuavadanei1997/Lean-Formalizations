module

public import GiantVortex.EmptyCoreCoefficientCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicit second derivative of the empty-core potential away from the origin. -/

public section
open Filter
namespace GiantVortex.EmptyCore

theorem potential_deriv_expanded (N R β x : ℝ) (hR : R ≠ 0) (hu : R - x ≠ 0) :
    deriv (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2)) x =
      2 * (N ^ 2 - 1 / 4) / (R - x) ^ 3 - 2 * N ^ 2 * (R - x) / R ^ 4 := by
  rw [(potential_hasDerivAt N R β x hu).deriv]
  field_simp [hu, hR]
  ring

theorem potential_jet_hasDerivAt (N R x : ℝ) (hu : R - x ≠ 0) :
    HasDerivAt
      (fun t => 2 * (N ^ 2 - 1 / 4) / (R - t) ^ 3 - 2 * N ^ 2 * (R - t) / R ^ 4)
      (6 * (N ^ 2 - 1 / 4) / (R - x) ^ 4 + 2 * N ^ 2 / R ^ 4) x := by
  have h := (hasDerivAt_id x).const_sub R
  have hd := ((hasDerivAt_const x (2 * (N ^ 2 - 1 / 4))).div (h.pow 3)
    (pow_ne_zero 3 hu)).sub ((h.const_mul (2 * N ^ 2)).div_const (R ^ 4))
  simp only [Pi.div_def, Pi.sub_def, Pi.pow_apply, id_eq, Nat.cast_ofNat,
    Nat.reduceSub] at hd
  convert hd using 1
  field_simp [hu]
  ring

theorem potential_second_deriv (N R β x : ℝ) (hR : R ≠ 0) (hu : R - x ≠ 0) :
    deriv (deriv (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2))) x =
      6 * (N ^ 2 - 1 / 4) / (R - x) ^ 4 + 2 * N ^ 2 / R ^ 4 := by
  have he : deriv (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2)) =ᶠ[nhds x]
      (fun t => 2 * (N ^ 2 - 1 / 4) / (R - t) ^ 3 - 2 * N ^ 2 * (R - t) / R ^ 4) := by
    filter_upwards [((continuous_const.sub continuous_id).continuousAt.eventually_ne hu)] with t ht
    exact potential_deriv_expanded N R β t hR ht
  exact he.deriv_eq.trans (potential_jet_hasDerivAt N R x hu).deriv

end GiantVortex.EmptyCore
end
