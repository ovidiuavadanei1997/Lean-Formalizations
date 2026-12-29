module

public import GiantVortex.TerminalWKBShiftedReflection

/-! Transport of the actual right-ray integral equation to the reflected Volterra operator. -/

public section
open Set Real MeasureTheory
open scoped BoundedContinuousFunction
namespace GiantVortex.TerminalWKB

theorem reflectedBCF_fixedPoint {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (v : Ici L →ᵇ ℝ)
    (hv : ∀ y : Ici L, v y = 1 + ∫ t : ℝ in Ici 0,
      shiftedKernel p E L y (projIci 0 t) * v (projIci L (L + t))) :
    reflectedBCF v = 1 + PrivateVolterraOperator.operator
      (continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L) hi
      (fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t))))
      (reflectedBCF v) := by
  refine BoundedContinuousFunction.ext (fun x => ?_)
  change reflectedBCF v x = 1 + ∫ s : ℝ in Iic (-L),
    reflectedKernel p E L x s * PrivateVolterraOperator.extend (-L) (reflectedBCF v) s
  exact (hv (projIci L (-(x : ℝ)))).trans (congrArg (fun z : ℝ => 1 + z) (by
    simpa only [projIci_of_mem (a := L) (x := -(x : ℝ))
      (show L ≤ -(x : ℝ) by simpa only [neg_neg] using neg_le_neg x.property), neg_neg]
      using shifted_integral_eq_reflected p E L v (projIci L (-(x : ℝ)))))

end GiantVortex.TerminalWKB
end
