module

public import GiantVortex.InterfaceWKBGaussianData
public import GiantVortex.InterfaceWKBSymbolNumeric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Positivity and C² regularity of the literal limiting momentum. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem inward_gamma_linear_lower (β : Ioo (0 : ℝ) 4) (η : ℝ) :
    sqrt (β : ℝ) * η ≤ (interfaceOrbit β).2 (-η) := by
  exact sub_nonneg.mp (by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (InterfaceLeftGaussian.affine_remainder_nonneg
        (((interfaceOrbit_characterization β).1 _).mpr rfl) (-η)))

theorem limiting_momentum_properties (β : Ioo (0 : ℝ) 4) {L : ℝ} (hL : 2 ≤ L) :
    let Γ := fun η => (interfaceOrbit β).2 (-η)
    let p := fun η => sqrt (Γ η ^ 2 - (β : ℝ))
    ContDiffOn ℝ 2 p (Ici L) ∧ ∀ η ∈ Ici L,
      0 < p η ∧ Γ η ≤ 2 * p η ∧ p η ≤ Γ η ∧ (sqrt (β : ℝ) / 2) * η ≤ p η := by
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hB (η : ℝ) (hη : L ≤ η) :=
    momentum_bounds β.property.1 (hL.trans hη) (inward_gamma_linear_lower β η)
  exact ⟨(((hU.2.1.comp contDiff_id.neg).pow 2).sub contDiff_const).contDiffOn.sqrt
      (fun η hη => (hB η hη).1.ne'),
    fun η hη => ⟨sqrt_pos.mpr (hB η hη).1,
      by simpa only [mul_comm] using (div_le_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).mp (hB η hη).2.1,
      (hB η hη).2.2,
      by simpa only [div_mul_eq_mul_div] using
        (div_le_div_of_nonneg_right (inward_gamma_linear_lower β η) (show (0 : ℝ) ≤ 2 from zero_le_two)).trans
          (hB η hη).2.1⟩⟩

end GiantVortex.InterfaceWKB
end
