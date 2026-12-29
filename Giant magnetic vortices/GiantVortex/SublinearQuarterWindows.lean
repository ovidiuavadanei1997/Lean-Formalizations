module

public import GiantVortex.SublinearGaussianWindows
import Mathlib.Tactic.Linarith

/-! A fixed fractional core contains every fixed sublinear window eventually. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem eventually_quarter_core_window (α L T : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ R : ℝ in atTop, T ≤ R ∧ 4 ≤ R ∧ R ^ α ≤ R / 4 ∧ L ≤ R ^ α := by
  have hsmall := (tendsto_rpow_atTop (sub_pos.mpr hα1)).eventually (eventually_ge_atTop (4 : ℝ))
  have hlarge := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop L)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4 : ℝ), hsmall, hlarge] with R hT hR hsmall hlarge
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hp : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
  have hratio : 4 ≤ R / R ^ α := by simpa only [Real.rpow_sub hR0, Real.rpow_one] using hsmall
  have hprod := (le_div_iff₀ hp).mp hratio
  exact ⟨hT, hR, by linarith only [hprod], hlarge⟩

end GiantVortex.RadialCore
end
