module

public import GiantVortex.RadialTranslationDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact transfer of the two radial ODEs under the manuscript's change of variables.
These ordinary calculus lemmas take the radial ODEs as inputs. They do not
replace the missing variational theorem that produces those inputs. -/

public section
open Set
namespace GiantVortex.RadialTranslationCalculus

theorem translated_scalar_equation {φ a : ℝ → ℝ} {n β R y : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hy : 0 < R + y)
    (heq : deriv (deriv φ) (R + y) + (R + y)⁻¹ * deriv φ (R + y) =
      n ^ 2 / (R + y) ^ 2 * (a (R + y)) ^ 2 * φ (R + y) +
        β * φ (R + y) * ((φ (R + y)) ^ 2 - 1)) :
    deriv (deriv (fun t => φ (R + t))) y +
      (R + y)⁻¹ * deriv (fun t => φ (R + t)) y =
      (n / (R + y) * a (R + y)) ^ 2 * φ (R + y) +
        β * φ (R + y) * ((φ (R + y)) ^ 2 - 1) := by
  rw [deriv_deriv_translate hφ hy, deriv_translate hφ hy, heq]
  simp only [mul_pow, div_pow]

theorem translated_gauge_equation {φ a : ℝ → ℝ} {n R y : ℝ}
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (hy : 0 < R + y)
    (heq : deriv (deriv a) (R + y) - (R + y)⁻¹ * deriv a (R + y) =
      2 * a (R + y) * (φ (R + y)) ^ 2) :
    deriv (deriv (fun t => n / (R + t) * a (R + t))) y +
      (R + y)⁻¹ * deriv (fun t => n / (R + t) * a (R + t)) y -
        (R + y)⁻¹ ^ 2 * (n / (R + y) * a (R + y)) =
      2 * (n / (R + y) * a (R + y)) * (φ (R + y)) ^ 2 := by
  rw [deriv_deriv_weighted_translate ha hy, deriv_weighted_translate ha hy]
  have hd : deriv (deriv a) (R + y) =
      (R + y)⁻¹ * deriv a (R + y) + 2 * a (R + y) * (φ (R + y)) ^ 2 := by
    linarith only [heq]
  rw [hd]
  field_simp [ne_of_gt hy]
  ring

end GiantVortex.RadialTranslationCalculus
end
