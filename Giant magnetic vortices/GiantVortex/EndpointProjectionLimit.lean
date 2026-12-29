module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Ring

/-! Endpoint projection from the exact unit-Wronskian decomposition.
The growing contribution is controlled before dividing by the positive
limiting recessive value, as in the left-projection argument. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.EndpointProjectionLimit

theorem wronskian_decomposition {d dp g gp ψ ψp : ℝ}
    (hW : d * gp - dp * g = 1) :
    ψ = (ψ * gp - ψp * g) * d + (d * ψp - dp * ψ) * g := by
  calc
    ψ = ψ * (d * gp - dp * g) := by rw [hW, mul_one]
    _ = _ := by ring

theorem projected_limits {ι : Type*} {l : Filter ι}
    {a A B d g gp ψ : ι → ℝ} {d₀ ψ₀ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hd₀ : d₀ ≠ 0)
    (hd : Tendsto d l (𝓝 d₀)) (hψ : Tendsto (fun i => a i * ψ i) l (𝓝 ψ₀))
    (hg : Tendsto (fun i => a i * |B i| * (|g i| + |gp i|)) l (𝓝 0))
    (hrep : ∀ᶠ i in l, ψ i = A i * d i + B i * g i) :
    Tendsto (fun i => a i * A i * d i) l (𝓝 ψ₀) ∧
      Tendsto (fun i => a i * A i) l (𝓝 (ψ₀ / d₀)) := by
  have hBg : Tendsto (fun i => a i * B i * g i) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => a i * |B i| * (|g i| + |gp i|)) ?_ hg
    filter_upwards [] with i
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (mul_nonneg (ha i) (abs_nonneg _))
  have hprod : Tendsto (fun i => a i * A i * d i) l (𝓝 ψ₀) := by
    have ht := hψ.sub hBg
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [hrep] with i hi
    rw [hi]
    ring
  refine ⟨hprod, ?_⟩
  apply (hprod.div hd hd₀).congr'
  filter_upwards [hd.eventually (isOpen_ne.mem_nhds hd₀)] with i hi
  exact mul_div_cancel_right₀ _ hi

end GiantVortex.EndpointProjectionLimit
end
