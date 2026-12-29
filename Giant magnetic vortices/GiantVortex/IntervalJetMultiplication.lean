module

public import GiantVortex.ContinuousIntervalMixedResponse

/-! Literal multiplication of intrinsic interval jets and its linear action. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

/-- The pointwise product, with its product-rule first jet. -/
@[expose] def multiply {K T : ℝ} (hKT : K ≤ T) (z u : Jet K T) : Jet K T :=
  let f := IccExtend hKT (value z)
  let fp := IccExtend hKT (velocity z)
  let g := IccExtend hKT (value u)
  let gp := IccExtend hKT (velocity u)
  ofFunctions (fun x => f x * g x) (fun x => fp x * g x + f x * gp x)
    ((value z).continuous.Icc_extend'.mul (value u).continuous.Icc_extend').continuousOn
    (((velocity z).continuous.Icc_extend'.mul (value u).continuous.Icc_extend').add
      ((value z).continuous.Icc_extend'.mul (velocity u).continuous.Icc_extend')).continuousOn
    (fun _ hx => (hasDerivWithinAt_clamped_jet hKT z hx).mul
      (hasDerivWithinAt_clamped_jet hKT u hx))

/-- The product's value is the pointwise product of intrinsic values. -/
theorem value_multiply {K T : ℝ} (hKT : K ≤ T) (z u : Jet K T) (x : Icc K T) :
    value (multiply hKT z u) x = value z x * value u x := by
  change IccExtend hKT (value z) x * IccExtend hKT (value u) x = _
  simp only [IccExtend_of_mem hKT (value z) x.property, IccExtend_of_mem hKT (value u) x.property]

/-- The product's first jet is the intrinsic product rule. -/
theorem velocity_multiply {K T : ℝ} (hKT : K ≤ T) (z u : Jet K T) (x : Icc K T) :
    velocity (multiply hKT z u) x = velocity z x * value u x + value z x * velocity u x := by
  change IccExtend hKT (velocity z) x * IccExtend hKT (value u) x +
    IccExtend hKT (value z) x * IccExtend hKT (velocity u) x = _
  simp only [IccExtend_of_mem hKT (velocity z) x.property, IccExtend_of_mem hKT (value u) x.property,
    IccExtend_of_mem hKT (value z) x.property, IccExtend_of_mem hKT (velocity u) x.property]

/-- Multiplication by a fixed intrinsic jet preserves addition. -/
theorem multiply_add {K T : ℝ} (hKT : K < T) (z u v : Jet K T) :
    multiply hKT.le z (u + v) = multiply hKT.le z u + multiply hKT.le z v :=
  ext_value hKT (fun x => (value_multiply hKT.le z (u + v) x).trans
    ((mul_add (value z x) (value u x) (value v x)).trans
      (congrArg₂ (fun a b : ℝ => a + b) (value_multiply hKT.le z u x).symm
        (value_multiply hKT.le z v x).symm)))

/-- Multiplication by a fixed intrinsic jet preserves real scalar multiplication. -/
theorem multiply_smul {K T : ℝ} (hKT : K < T) (z u : Jet K T) (c : ℝ) :
    multiply hKT.le z (c • u) = c • multiply hKT.le z u :=
  ext_value hKT (fun x => (value_multiply hKT.le z (c • u) x).trans
    ((mul_left_comm (value z x) c (value u x)).trans
      (congrArg (fun a : ℝ => c * a) (value_multiply hKT.le z u x).symm)))

/-- Pointwise multiplication by a fixed jet, packaged as a linear map. -/
@[expose] def multiplicationLinearMap {K T : ℝ} (hKT : K < T) (z : Jet K T) :
    Jet K T →ₗ[ℝ] Jet K T where
  toFun := multiply hKT.le z
  map_add' := multiply_add hKT z
  map_smul' := fun c u => multiply_smul hKT z u c

end GiantVortex.IntervalC1
end
