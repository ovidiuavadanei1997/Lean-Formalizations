module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Exact finite differences recover the directional derivative of the
quadratic/cubic source polynomial. No operator-norm parameter continuity is assumed. -/

noncomputable section
public section
open scoped BoundedContinuousFunction
namespace GiantVortex.NonlinearLeft

set_option backward.isDefEq.respectTransparency false in
theorem source_directional_derivative_finite_difference {X T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace T]
    (a b : X →L[ℝ] (T →ᵇ ℝ)) (A D : T →ᵇ ℝ) (β : ℝ) :
    let Ns : X → (T →ᵇ ℝ) := fun z =>
      (2:ℝ) • (A*b z*a z)+D*(b z)^2*a z+β • (D*(a z)^3)
    let Nm : X → (T →ᵇ ℝ) := fun z => (2:ℝ) • (A*(a z)^2+D*b z*(a z)^2)
    ∀ z u : X,
      HasDerivAt (fun t : ℝ => Ns (z+t • u))
        ((4/3:ℝ) • (Ns (z+(1/2:ℝ) • u)-Ns (z-(1/2:ℝ) • u))-
          (1/6:ℝ) • (Ns (z+u)-Ns (z-u))) 0 ∧
      HasDerivAt (fun t : ℝ => Nm (z+t • u))
        ((4/3:ℝ) • (Nm (z+(1/2:ℝ) • u)-Nm (z-(1/2:ℝ) • u))-
          (1/6:ℝ) • (Nm (z+u)-Nm (z-u))) 0 := by
  intro Ns Nm z u
  have hline : HasDerivAt (fun t : ℝ => z+t • u) u 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have ha : HasDerivAt (fun t : ℝ => a (z+t • u)) (a u) 0 :=
    a.hasFDerivAt.comp_hasDerivAt 0 hline
  have hb : HasDerivAt (fun t : ℝ => b (z+t • u)) (b u) 0 :=
    b.hasFDerivAt.comp_hasDerivAt 0 hline
  have hs := ((((hb.const_mul A).mul ha).const_smul (2:ℝ)).add
    (((hb.pow 2).const_mul D).mul ha)).add (((ha.pow 3).const_mul D).const_smul β)
  have hm := (((ha.pow 2).const_mul A).add
    ((hb.const_mul D).mul (ha.pow 2))).const_smul (2:ℝ)
  constructor
  · apply hs.congr_deriv
    apply BoundedContinuousFunction.ext
    intro x
    simp only [Ns,Pi.pow_apply,zero_smul,add_zero,map_add,map_sub,map_smul,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.pow_apply,smul_eq_mul]
    norm_num
    ring
  · apply hm.congr_deriv
    apply BoundedContinuousFunction.ext
    intro x
    simp only [Nm,Pi.pow_apply,zero_smul,add_zero,map_add,map_sub,map_smul,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.pow_apply,smul_eq_mul]
    norm_num
    ring

end GiantVortex.NonlinearLeft
end
