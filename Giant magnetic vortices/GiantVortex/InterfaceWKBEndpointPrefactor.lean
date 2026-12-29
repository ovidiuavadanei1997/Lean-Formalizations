module

public import GiantVortex.InterfaceMomentumAffineError
public import GiantVortex.CoreWKBPrefactorNumeric
public import GiantVortex.FiniteWeberModelEndpoint
import Mathlib.Tactic.Ring

/-! Uniform inverse-square comparison of the limiting WKB endpoint prefactor. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_endpoint_prefactor_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ η : ℝ, 2 ≤ η →
      let p := sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
      |sqrt (sqrt (β : ℝ) * η / p) - 1| ≤ C / η ^ 2 := by
  obtain ⟨K, A, hK, hA, hdata⟩ := exists_uniform_momentum_affine_error J hJ
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro β hβ η hη p
  obtain ⟨hp, hscale, he⟩ := hdata β hβ η hη
  have hηpos : 0 < η := zero_lt_two.trans_le hη
  have hi : 1 / p ≤ K / η := (div_le_div_iff₀ hp hηpos).mpr (by simpa only [one_mul] using hscale)
  exact calc
    _ ≤ |p - sqrt (β : ℝ) * η| / p :=
      CoreWKB.symbol_prefactor_value (sqrt_pos.mpr β.property.1) hηpos hp
    _ = |p - sqrt (β : ℝ) * η| * (1 / p) := by ring
    _ ≤ (A / η) * (K / η) := mul_le_mul
      ((le_div_iff₀ hηpos).mpr (by simpa only [mul_comm] using he)) hi
        (one_div_pos.mpr hp).le (div_nonneg hA.le hηpos.le)
    _ = A * K / η ^ 2 := by ring

end GiantVortex.InterfaceWKB
end
