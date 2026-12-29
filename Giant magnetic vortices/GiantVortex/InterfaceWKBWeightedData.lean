module

public import GiantVortex.InterfaceWKBGaussianData
public import GiantVortex.InterfaceWKBWeightedGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform weighted scalar and magnetic data for the canonical interface. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_weighted_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ k G A : ℝ, 0 < k ∧ 0 < G ∧ 0 < A ∧
      ∀ β ∈ J, ∀ η : ℝ, 1 ≤ η →
        k * η ≤ (interfaceOrbit β).2 (-η) ∧
        (interfaceOrbit β).2 (-η) ≤ G * η ∧
        |deriv (interfaceOrbit β).2 (-η)| ≤ 2 ∧
        η * |deriv (deriv (interfaceOrbit β).2) (-η)| ≤ 2 * G * A ∧
        η ^ 2 * (interfaceOrbit β).1 (-η) ^ 2 ≤ A := by
  obtain ⟨k, c, C, hk, hc, hC, hb⟩ := exists_uniform_gaussian_data J hJ
  refine ⟨k, 2 + C, C ^ 2 * (exp c * 2 / c ^ 2), hk, by positivity, by positivity,
    fun β hβ η hη => ?_⟩
  have hΦ : |(interfaceOrbit β).1 (-η)| ≤ C * exp (-c * η ^ 2) := by
    linarith only [(hb β hβ η hη).1, abs_nonneg (deriv (interfaceOrbit β).1 (-η)),
      abs_nonneg ((interfaceOrbit β).2 (-η) - sqrt (β : ℝ) * η),
      abs_nonneg (deriv (interfaceOrbit β).2 (-η) + sqrt (β : ℝ))]
  have hroot : sqrt (β : ℝ) ≤ 2 := sqrt_le_iff.mpr
    ⟨zero_le_two, by nlinarith only [β.property.2]⟩
  have hΓ : (interfaceOrbit β).2 (-η) ≤ (2 + C) * η := by
    nlinarith only [(hb β hβ η hη).1, abs_nonneg ((interfaceOrbit β).1 (-η)),
      abs_nonneg (deriv (interfaceOrbit β).1 (-η)),
      abs_nonneg (deriv (interfaceOrbit β).2 (-η) + sqrt (β : ℝ)),
      le_abs_self ((interfaceOrbit β).2 (-η) - sqrt (β : ℝ) * η),
      mul_le_mul_of_nonneg_right hroot (zero_le_one.trans hη),
      mul_le_mul_of_nonneg_left (RadialFiniteWeber.quadratic_gaussian_bounds hc hη).1 hC.le,
      mul_le_mul_of_nonneg_left hη hC.le]
  exact
    let hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    let hS := (interfaceOrbit_characterization β).2.1 (-η)
    let hA := gaussian_square_weighted_bound hc hη hΦ
    ⟨(hb β hβ η hη).2, hΓ,
      by simpa only [abs_of_neg hS.2.2.2.2.2.1] using
        (show -deriv (interfaceOrbit β).2 (-η) ≤ 2 by
          linarith only [hS.2.2.2.2.1, hroot]),
      calc
        η * |deriv (deriv (interfaceOrbit β).2) (-η)| =
            η * (2 * (interfaceOrbit β).2 (-η) * (interfaceOrbit β).1 (-η) ^ 2) := by
          simp only [hU.2.2.2.1 (-η), abs_mul, abs_of_pos hS.2.2.2.1,
            abs_of_nonneg (sq_nonneg ((interfaceOrbit β).1 (-η))),
            abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
        _ ≤ η * (2 * ((2 + C) * η) * (interfaceOrbit β).1 (-η) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ zero_le_two)
              (sq_nonneg _)) (zero_le_one.trans hη)
        _ = (2 * (2 + C)) * (η ^ 2 * (interfaceOrbit β).1 (-η) ^ 2) := by ring
        _ ≤ (2 * (2 + C)) * (C ^ 2 * (exp c * 2 / c ^ 2)) :=
          mul_le_mul_of_nonneg_left hA (by positivity),
      hA⟩

end GiantVortex.InterfaceWKB
end
