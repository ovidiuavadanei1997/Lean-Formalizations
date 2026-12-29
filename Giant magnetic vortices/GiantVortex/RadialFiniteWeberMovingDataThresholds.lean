module

public import GiantVortex.PositiveParameterInterval
public import GiantVortex.SublinearGaussianWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Compact coupling enclosure and arbitrary fractional moving-window thresholds. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

/-- The compact positive coupling lower bound also covers an empty parameter set. -/
theorem moving_data_coupling_lower (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ βlo : ℝ, 0 < βlo ∧ βlo ≤ 1 ∧ ∀ β ∈ J, βlo ≤ (β : ℝ) := by
  obtain ⟨b, hb, hbJ⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn (fun β _ => β.property.1)
  exact ⟨min 1 b, lt_min zero_lt_one hb, min_le_left _ _, fun β hβ => (min_le_right _ _).trans (hbJ β hβ)⟩

/-- Any fixed multiple of a sublinear window is eventually below the radius. -/
theorem eventually_moving_data_window (α L Q : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ L < R ^ α ∧ Q * R ^ α ≤ R := by
  have hsmall := (tendsto_rpow_atTop (sub_pos.mpr hα1)).eventually (eventually_ge_atTop Q)
  have hlarge := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (L + 1))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall, hlarge] with R hR hsmall hlarge
  have hR0 : 0 < R := by linarith
  have hpow : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
  have hratio : Q ≤ R / R ^ α := by simpa only [Real.rpow_sub hR0, Real.rpow_one] using hsmall
  exact ⟨hR, by linarith, (le_div_iff₀ hpow).mp hratio⟩

end GiantVortex.RadialFiniteWeber
end
