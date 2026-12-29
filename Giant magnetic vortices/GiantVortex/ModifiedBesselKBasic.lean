module

public import GiantVortex.ModifiedBesselIntegralK
public import GiantVortex.HyperbolicLaplaceBounds

/-! Convergence on the entire positive-argument carrier of the literal K
integral, for every real order. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem K_integrable (ν : ℝ) (x : Ioi (0 : ℝ)) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(x : ℝ) * Real.cosh t) * Real.cosh (ν * t)) (Ioi 0) :=
  HyperbolicLaplace.integrable_exp_cosh_mul_cosh x.property ν

theorem K_pos (ν : ℝ) (x : Ioi (0 : ℝ)) : 0 < K ν x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun t =>
      (mul_pos (Real.exp_pos (-(x : ℝ) * Real.cosh t)) (Real.cosh_pos (ν * t))).le))
    (K_integrable ν x)).2
  have heq : (Function.support (fun t : ℝ =>
      Real.exp (-(x : ℝ) * Real.cosh t) * Real.cosh (ν * t))) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun t _ =>
      (mul_pos (Real.exp_pos (-(x : ℝ) * Real.cosh t)) (Real.cosh_pos (ν * t))).ne')
  simp only [heq, Real.volume_Ioi, ENNReal.zero_lt_top]

end GiantVortex.ModifiedBessel
end
