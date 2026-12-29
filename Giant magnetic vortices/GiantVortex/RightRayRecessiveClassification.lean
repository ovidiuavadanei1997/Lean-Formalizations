module

public import GiantVortex.LeftlineRecessiveStateClassificationV1
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Proportionality of actual decaying states of the same right-ray equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightRayRecessiveClassification

theorem scale_eq_on_Ici_of_zero_state_traces {L : ℝ} (Q u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Ici L, HasDerivWithinAt u (up x) (Ici L) x)
    (hup : ∀ x ∈ Ici L, HasDerivWithinAt up (Q x * u x) (Ici L) x)
    (hv : ∀ x ∈ Ici L, HasDerivWithinAt v (vp x) (Ici L) x)
    (hvp : ∀ x ∈ Ici L, HasDerivWithinAt vp (Q x * v x) (Ici L) x)
    (hpos : ∀ x ∈ Ici L, 0 < v x)
    (hu0 : Tendsto u atTop (𝓝 0)) (hup0 : Tendsto up atTop (𝓝 0))
    (hv0 : Tendsto v atTop (𝓝 0)) (hvp0 : Tendsto vp atTop (𝓝 0)) :
    ∀ x ∈ Ici L, u x = (u L / v L) * v x ∧ up x = (u L / v L) * vp x := by
  have hm : MapsTo (fun x : ℝ => -x) (Iic (-L)) (Ici L) :=
    fun x hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx
  have hj (f fp : ℝ → ℝ)
      (hf : ∀ x ∈ Ici L, HasDerivWithinAt f (fp x) (Ici L) x) :
      ∀ y ∈ Iic (-L), HasDerivWithinAt (fun t => f (-t)) (-fp (-y)) (Iic (-L)) y :=
    fun y hy => by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
        (hf (-y) (hm hy)).comp y (hasDerivWithinAt_id y (Iic (-L))).neg hm
  have hleft := (LeftlineRecessiveStateClassificationV1.existsUnique_amplitude_of_zero_state_traces
    (fun y => Q (-y)) (fun y => u (-y)) (fun y => -up (-y))
    (fun y => v (-y)) (fun y => -vp (-y)) (hj u up hu)
    (fun y hy => by simpa only [neg_neg] using (hj up (fun t => Q t * u t) hup y hy).fun_neg)
    (hj v vp hv)
    (fun y hy => by simpa only [neg_neg] using (hj vp (fun t => Q t * v t) hvp y hy).fun_neg)
    (fun y hy => hpos (-y) (hm hy))
    (hu0.comp tendsto_neg_atBot_atTop)
    (by simpa only [Function.comp_def, neg_zero] using (hup0.comp tendsto_neg_atBot_atTop).neg)
    (hv0.comp tendsto_neg_atBot_atTop)
    (by simpa only [Function.comp_def, neg_zero] using (hvp0.comp tendsto_neg_atBot_atTop).neg)).1
  exact fun x hx => by
    simpa only [neg_neg, mul_neg, neg_inj] using hleft (-x) (neg_le_neg hx)

end GiantVortex.RightRayRecessiveClassification
end
