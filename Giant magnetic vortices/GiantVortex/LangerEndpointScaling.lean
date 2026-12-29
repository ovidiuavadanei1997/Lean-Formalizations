module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring

/-! The two elementary radius factors in normalized Langer endpoint jets.
The square-root derivative term is retained until its limit is proved. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.LangerEndpointScaling

theorem radius_factors_tendsto {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hR : ∀ i, 0 < R i) (hRinf : Tendsto R l atTop) (L : ℝ) :
    Tendsto (fun i => (Real.sqrt (R i))⁻¹ * Real.sqrt (R i - L)) l (𝓝 1) ∧
      Tendsto (fun i => (Real.sqrt (R i))⁻¹ / (2 * Real.sqrt (R i - L))) l (𝓝 0) := by
  have hfrac : Tendsto (fun i => 1 - L / R i) l (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hRinf.const_div_atTop L)
  have hs := (Real.continuous_sqrt.tendsto 1).comp hfrac
  rw [Real.sqrt_one] at hs
  have hscale : Tendsto (fun i => (Real.sqrt (R i))⁻¹ * Real.sqrt (R i - L)) l (𝓝 1) := by
    apply hs.congr
    intro i
    rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div' _ (hR i).le, sub_div, div_self (hR i).ne']
    rfl
  have hminus : Tendsto (fun i => R i - L) l atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right l (-L) hRinf
  have ha := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hRinf)
  have hb := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hminus)
  refine ⟨hscale, ?_⟩
  simpa only [Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_zero, zero_mul] using ha.mul (hb.mul_const (2 : ℝ)⁻¹)

theorem normalized_jets_tendsto {ι : Type*} {l : Filter ι} {R φ φp : ι → ℝ}
    {a b : ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R l atTop) (L : ℝ)
    (hφ : Tendsto φ l (𝓝 a)) (hφp : Tendsto φp l (𝓝 b)) :
    Tendsto (fun i => (Real.sqrt (R i))⁻¹ * (Real.sqrt (R i - L) * φ i)) l (𝓝 a) ∧
      Tendsto (fun i => (Real.sqrt (R i))⁻¹ *
        (Real.sqrt (R i - L) * φp i - φ i / (2 * Real.sqrt (R i - L)))) l (𝓝 b) := by
  obtain ⟨hs, he⟩ := radius_factors_tendsto hR hRinf L
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, mul_assoc] using hs.mul hφ
  · have ht := (hs.mul hφp).sub (he.mul hφ)
    simp only [one_mul, zero_mul, sub_zero] at ht
    apply ht.congr
    intro i
    ring

end GiantVortex.LangerEndpointScaling
end
