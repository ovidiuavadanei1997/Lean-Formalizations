module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A first correction at a singular endpoint determines the scaled leading coefficient. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.ScaledSingularLimit

theorem tendsto_of_correction {f : ℝ → ℝ} {p c : ℝ}
    (hc : Tendsto (fun u : ℝ => (f u - p / u) / u) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ => u * f u) (𝓝[>] 0) (𝓝 p) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hc.mul (hu.pow 2)).add_const p
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  field_simp [hu.ne']
  ring

theorem eventually_pos_of_scaled_tendsto {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : Tendsto (fun u : ℝ => u * f u) (𝓝[>] 0) (𝓝 p)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u := by
  filter_upwards [self_mem_nhdsWithin, hf.eventually (lt_mem_nhds hp)] with u hu huf
  exact (mul_pos_iff_of_pos_left hu).mp huf

end GiantVortex.ScaledSingularLimit
end
