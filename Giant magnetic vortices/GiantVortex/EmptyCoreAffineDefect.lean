module

public import GiantVortex.EmptyCoreCoefficientCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact affine coefficient defects used in the Weber comparison. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_affine_defect (N R b η : ℝ) (hR : R ≠ 0) (hu : R - η ≠ 0) :
    N / (R - η) - N * (R - η) / R ^ 2 - b * η =
      (2 * N / R ^ 2 - b) * η + N / R ^ 2 * η ^ 2 / (R - η) := by
  field_simp [hR, hu]
  ring

theorem gauge_jet_affine_defect (N R b η : ℝ) (hR : R ≠ 0) (hu : R - η ≠ 0) :
    N / (R - η) ^ 2 + N / R ^ 2 - b =
      (2 * N / R ^ 2 - b) + N / R ^ 2 * η * (2 * R - η) / (R - η) ^ 2 := by
  field_simp [hR, hu]
  ring

theorem potential_weber_defect (N R b η : ℝ) :
    ((N / (R - η) - N * (R - η) / R ^ 2) ^ 2 - b ^ 2 -
      1 / (4 * (R - η) ^ 2)) - (b ^ 2 * η ^ 2 - b ^ 2) =
      (N / (R - η) - N * (R - η) / R ^ 2 - b * η) *
        (N / (R - η) - N * (R - η) / R ^ 2 + b * η) -
          1 / (4 * (R - η) ^ 2) := by
  ring

theorem potential_weber_defect_hasDerivAt (N R b η : ℝ) (hu : R - η ≠ 0) :
    HasDerivAt (fun t => ((N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - b ^ 2 -
      1 / (4 * (R - t) ^ 2)) - (b ^ 2 * t ^ 2 - b ^ 2))
      (2 * (N / (R - η) - N * (R - η) / R ^ 2 - b * η) *
          (N / (R - η) ^ 2 + N / R ^ 2) +
        2 * b * η * (N / (R - η) ^ 2 + N / R ^ 2 - b) -
        1 / (2 * (R - η) ^ 3)) η := by
  have hd := (potential_hasDerivAt N R (b ^ 2) η hu).sub
    ((((hasDerivAt_id η).pow 2).const_mul (b ^ 2)).sub_const (b ^ 2))
  simp only [Pi.sub_def, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  convert hd using 1
  ring

end GiantVortex.EmptyCore
end
