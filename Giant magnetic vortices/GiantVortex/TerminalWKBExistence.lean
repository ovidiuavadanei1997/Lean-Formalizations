module

public import GiantVortex.TerminalWKBCorrection
import Mathlib.Tactic.NormNum

/-! A normalized C² correction produced by the actual infinite Volterra operator. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem exists_normalized_inward_correction {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 p (Ici L)) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ici L) ∧ Tendsto f atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin f (Ici L)) (Ici L) η =
        E η * f η + (2 * p η + derivWithin p (Ici L) η / p η) * derivWithin f (Ici L) η) ∧
      (∀ η ∈ Ici L, ‖f η - 1‖ ≤ cumulativeMass (reflectedDensity p E) (-η) *
        exp (cumulativeMass (reflectedDensity p E) (-η))) ∧
      (∀ η : ℝ, ‖f η‖ ≤ exp (cumulativeMass (reflectedDensity p E) (-L))) := by
  obtain ⟨w, hw, _hunique, ht, hb, he⟩ := exists_unique_reflected_solution hp hp0 hE L hi
  exact
    let hf := reflected_fixedPoint_eq_response hp hp0 hE L hi w hw
    ⟨inwardCorrection L w,
      contDiffOn_inwardCorrection hp hp0 hE L hi
        (hp1.comp contDiffOn_id.neg
          (fun _ hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx)) w hf,
      inwardCorrection_tendsto_one w ht,
      fun η hη => inwardCorrection_equation hp hp0 hE L hi hp1.differentiableOn_one w hf hη,
      fun η hη => by
        simpa only [inwardCorrection, PrivateVolterraOperator.extend,
          min_eq_left (neg_le_neg hη)] using he ⟨-η, neg_le_neg hη⟩,
      fun η => (norm_extend_le (-L) w (-η)).trans hb⟩

end GiantVortex.TerminalWKB
end
