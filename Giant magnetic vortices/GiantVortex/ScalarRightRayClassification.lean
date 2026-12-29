module

public import GiantVortex.PrivateScalarWronskian
import Mathlib.Tactic.Linarith

/-! Same-ODE classification on a right ray from a finite quotient limit.
Reflection retains the actual first and second endpoint jets. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarRightRayClassification

theorem scale_eq_on_Ici_of_finite_ratio {L A : ℝ} (Q u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Ici L, HasDerivWithinAt u (up x) (Ici L) x)
    (hup : ∀ x ∈ Ici L, HasDerivWithinAt up (Q x * u x) (Ici L) x)
    (hv : ∀ x ∈ Ici L, HasDerivWithinAt v (vp x) (Ici L) x)
    (hvp : ∀ x ∈ Ici L, HasDerivWithinAt vp (Q x * v x) (Ici L) x)
    (hpos : ∀ x ∈ Ici L, 0 < v x)
    (hvzero : Tendsto v atTop (𝓝 0))
    (hratio : Tendsto (fun x => u x / v x) atTop (𝓝 A)) :
    ∀ x ∈ Ici L, u x = A * v x ∧ up x = A * vp x := by
  have hm : MapsTo (fun x : ℝ => -x) (Iic (-L)) (Ici L) :=
    fun x hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx
  have hj (f fp : ℝ → ℝ)
      (hf : ∀ x ∈ Ici L, HasDerivWithinAt f (fp x) (Ici L) x) :
      ∀ y ∈ Iic (-L), HasDerivWithinAt (fun t => f (-t)) (-fp (-y)) (Iic (-L)) y :=
    fun y hy => by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
        (hf (-y) (hm hy)).comp y (hasDerivWithinAt_id y (Iic (-L))).neg hm
  have hleft := PrivateScalarWronskian.scale_eq_on_positive_ray_of_finite_ratio
    (fun y => Q (-y)) (fun y => u (-y)) (fun y => -up (-y))
    (fun y => v (-y)) (fun y => -vp (-y)) (hj u up hu)
    (fun y hy => by simpa only [neg_neg] using (hj up (fun t => Q t * u t) hup y hy).fun_neg)
    (hj v vp hv)
    (fun y hy => by simpa only [neg_neg] using (hj vp (fun t => Q t * v t) hvp y hy).fun_neg)
    (fun y hy => hpos (-y) (hm hy))
    (hvzero.comp tendsto_neg_atBot_atTop) (hratio.comp tendsto_neg_atBot_atTop)
  exact fun x hx => by
    simpa only [neg_neg, mul_neg, neg_inj] using hleft (-x) (neg_le_neg hx)

end GiantVortex.ScalarRightRayClassification
end
