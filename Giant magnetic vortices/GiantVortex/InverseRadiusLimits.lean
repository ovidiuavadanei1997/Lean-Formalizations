module

public import GiantVortex.InverseRadiusCalculus
import Mathlib.Tactic.FieldSimp

/-! Transporting regular-endpoint limits, without assumptions on competitor derivatives. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.InverseRadius

theorem coordinate_mem_ray {L u : ℝ} (hu : u ∈ Ioc 0 L) :
    coordinate u ∈ Iic (-L⁻¹) := by
  exact neg_le_neg ((inv_le_inv₀ (hu.1.trans_le hu.2) hu.1).mpr hu.2)

theorem value_eq_div (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    value f x = f (coordinate x) / coordinate x := by
  dsimp only [value, coordinate]
  field_simp [hx]

theorem value_ratio (f g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    value f x / value g x = f (coordinate x) / g (coordinate x) := by
  exact mul_div_mul_left _ _ (neg_ne_zero.mpr hx)

theorem value_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun u => f u / u) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (value f) atBot (𝓝 0) := by
  apply (hf.comp coordinate_tendsto).congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact (value_eq_div f hx.ne).symm

theorem ratio_tendsto {f g : ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun u => f u / g u) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun x => value f x / value g x) atBot (𝓝 A) := by
  apply (h.comp coordinate_tendsto).congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact (value_ratio f g hx.ne).symm

theorem value_eventually_pos {f : ℝ → ℝ}
    (hf : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u) :
    ∀ᶠ x in atBot, 0 < value f x := by
  filter_upwards [eventually_lt_atBot (0 : ℝ), coordinate_tendsto.eventually hf] with x hx hf
  exact mul_pos (neg_pos.mpr hx) hf

end GiantVortex.InverseRadius
end
