module

public import GiantVortex.TerminalWKBReflectedFixedPoint
public import GiantVortex.TerminalWKBExistence

/-! Regularity and normalization of a supplied, literal terminal fixed point.
The limit and bounds follow from the proved Volterra uniqueness theorem. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem inwardCorrection_properties_of_fixedPoint {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 p (Ici L)) (w : Iic (-L) →ᵇ ℝ)
    (hw : w = 1 + operator
      (continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L) hi
      (fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t)))) w) :
    let f := inwardCorrection L w
    ContDiffOn ℝ 2 f (Ici L) ∧ Tendsto f atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin f (Ici L)) (Ici L) η =
        E η * f η + (2 * p η + derivWithin p (Ici L) η / p η) * derivWithin f (Ici L) η) ∧
      (∀ η ∈ Ici L, ‖f η - 1‖ ≤ cumulativeMass (reflectedDensity p E) (-η) *
        exp (cumulativeMass (reflectedDensity p E) (-η))) := by
  obtain ⟨w₀, hw₀, hu, ht, _hb, he⟩ := exists_unique_reflected_solution hp hp0 hE L hi
  have heq : w = w₀ := hu w hw
  exact
    let hf := reflected_fixedPoint_eq_response hp hp0 hE L hi w hw
    ⟨contDiffOn_inwardCorrection hp hp0 hE L hi
        (hp1.comp contDiffOn_id.neg
          (fun _ hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx)) w hf,
      inwardCorrection_tendsto_one w (heq.symm ▸ ht),
      fun η hη => inwardCorrection_equation hp hp0 hE L hi hp1.differentiableOn_one w hf hη,
      fun η hη => by
        simpa only [inwardCorrection, PrivateVolterraOperator.extend,
          min_eq_left (neg_le_neg hη), heq] using he ⟨-η, neg_le_neg hη⟩⟩

end GiantVortex.TerminalWKB
end
