module

public import GiantVortex.PrivateVolterraOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Local regularity of the actual cumulative mass, including the closed
endpoint. The global primitive is used only to prove equality on the source ray. -/

public section

open Set MeasureTheory Filter
open scoped Topology

namespace GiantVortex.PrivateVolterraMassRegularity

open PrivateVolterraOperator

theorem cumulativeMass_eq_primitive {h : ℝ → ℝ} {c x : ℝ}
    (hi : IntegrableOn h (Iic c)) (hx : x ≤ c) :
    cumulativeMass h x = cumulativeMass h c + ∫ t in c..x, h t := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hi
    (hi.mono_set (Iic_subset_Iic.mpr hx))]
  change cumulativeMass h x = cumulativeMass h c +
    (cumulativeMass h x - cumulativeMass h c)
  ring

theorem cumulativeMass_hasDerivWithinAt {h : ℝ → ℝ} {c x : ℝ}
    (hc : Continuous h) (hi : IntegrableOn h (Iic c)) (hx : x ≤ c) :
    HasDerivWithinAt (cumulativeMass h) (h x) (Iic c) x := by
  have hd : HasDerivAt
      (fun u => cumulativeMass h c + ∫ t in c..u, h t) (h x) x :=
    (hc.integral_hasStrictDerivAt c x).hasDerivAt.const_add _
  exact hd.hasDerivWithinAt.congr
    (fun u hu => cumulativeMass_eq_primitive hi hu) (cumulativeMass_eq_primitive hi hx)

theorem cumulativeMass_continuousOn {h : ℝ → ℝ} {c : ℝ}
    (hc : Continuous h) (hi : IntegrableOn h (Iic c)) :
    ContinuousOn (cumulativeMass h) (Iic c) :=
  fun _x hx => (cumulativeMass_hasDerivWithinAt hc hi hx).continuousWithinAt

theorem cumulativeMass_hasDerivAt {h : ℝ → ℝ} {c x : ℝ}
    (hc : Continuous h) (hi : IntegrableOn h (Iic c)) (hx : x < c) :
    HasDerivAt (cumulativeMass h) (h x) x :=
  (cumulativeMass_hasDerivWithinAt hc hi hx.le).hasDerivAt (Iic_mem_nhds hx)

end GiantVortex.PrivateVolterraMassRegularity

end
