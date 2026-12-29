module

public import GiantVortex.PrivateGaussianMomentsBounds
import Mathlib.Tactic.Ring

/-! The actual inward derivative of the literal power-Gaussian normalizer. -/

public section
open Real
namespace GiantVortex.GaussianLogSlope
open PrivateGaussianMoments

theorem hasDerivAt_model (a k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ a * exp (-k * y ^ 2 / 2))
      ((a / x - k * x) * (x ^ a * exp (-k * x ^ 2 / 2))) x := by
  have hmodel : (fun y : ℝ => y ^ a * exp (-k * y ^ 2 / 2)) = density a (k / 2) := by
    funext y
    dsimp only [density]
    congr 2
    ring
  have hsub : density (a - 1) (k / 2) x = density a (k / 2) x / x := by
    dsimp only [density]
    rw [rpow_sub_one hx.ne']
    ring
  rw [hmodel]
  exact (density_hasDerivAt a (k / 2) hx).congr_deriv (by
    rw [hsub, density_shift a (k / 2) hx, ← hmodel]
    ring)

end GiantVortex.GaussianLogSlope
end
