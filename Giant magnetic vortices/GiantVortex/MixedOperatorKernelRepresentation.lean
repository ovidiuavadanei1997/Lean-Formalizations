module

public import GiantVortex.ContinuousIntervalMixedWeightedBound

/-! The exact integral representations used by weighted estimates of mixed operators. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1
open ScalarMixedKernelIntegral

theorem mixedIntegralOperator_kernel_representation {K T : ℝ} (hKT : K < T)
    (d ell : Jet K T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    let d0 := IccExtend hKT.le (value d)
    let dp0 := IccExtend hKT.le (velocity d)
    let ell0 := IccExtend hKT.le (value ell)
    let ellp0 := IccExtend hKT.le (velocity ell)
    let F0 := IccExtend hKT.le F
    IntervalIntegrable (fun s => kernel d0 ell0 x s * F0 s) volume K T ∧
    IntervalIntegrable (fun s => jetKernel d0 dp0 ell0 ellp0 x s * F0 s) volume K T ∧
    value (mixedIntegralOperator hKT d ell F) x = ∫ s in K..T, kernel d0 ell0 x s * F0 s ∧
    velocity (mixedIntegralOperator hKT d ell F) x =
      ∫ s in K..T, jetKernel d0 dp0 ell0 ellp0 x s * F0 s :=
  have hdc := (value d).continuous.Icc_extend' (h := hKT.le) |>.continuousOn
  have hellc := (value ell).continuous.Icc_extend' (h := hKT.le) |>.continuousOn
  have hFc := F.continuous.Icc_extend' (h := hKT.le) |>.continuousOn
  ⟨((continuousOn_kernel (x := (x : ℝ)) hdc hellc).mul hFc).intervalIntegrable_of_Icc hKT.le,
    intervalIntegrable_jetKernel_mul hdc hellc hFc x.property,
    (value_mixedIntegralResponse hKT.le d ell F x).trans
      (integralResponse_eq_response hdc hellc hFc x.property).symm,
    (velocity_mixedIntegralResponse hKT.le d ell F x).trans
      (integral_jetKernel_eq_responseJet hdc hellc hFc x.property).symm⟩

end GiantVortex.IntervalC1
end
