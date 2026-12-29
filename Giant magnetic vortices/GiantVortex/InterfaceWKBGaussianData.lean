module

public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Uniform raw data for the actual limiting WKB coefficients, obtained
from the canonical interface and its proved Gaussian bounds. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_gaussian_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ k c C : ℝ, 0 < k ∧ 0 < c ∧ 0 < C ∧
      ∀ β ∈ J, ∀ η : ℝ, 1 ≤ η →
        (|((interfaceOrbit β).1 (-η))| + |deriv (interfaceOrbit β).1 (-η)| +
          |(interfaceOrbit β).2 (-η) - sqrt (β : ℝ) * η| +
          |deriv (interfaceOrbit β).2 (-η) + sqrt (β : ℝ)| ≤ C * exp (-c * η ^ 2)) ∧
        k * η ≤ (interfaceOrbit β).2 (-η) := by
  obtain ⟨b, a, hb, ha, hba, hlower⟩ := InterfaceParameterWindow.exists_common_bounds J hJ
  obtain ⟨C, hC, hbound⟩ := InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  refine ⟨sqrt b, sqrt (b / 2) / 4, C, sqrt_pos.mpr hb,
    div_pos (sqrt_pos.mpr (div_pos hb zero_lt_two)) (by norm_num), hC, ?_⟩
  exact fun β hβ η hη =>
    let hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    ⟨by simpa only [mul_neg, ← sub_eq_add_neg, neg_sq] using
        hbound β (hlower β (subset_closure hβ)) (interfaceOrbit β) hU (-η) (neg_le_neg hη),
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hlower β (subset_closure hβ)))
        (zero_le_one.trans hη)).trans
          (sub_nonneg.mp (by simpa only [mul_neg, ← sub_eq_add_neg] using
            InterfaceLeftGaussian.affine_remainder_nonneg hU (-η)))⟩

end GiantVortex.InterfaceWKB
end
