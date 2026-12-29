module

public import GiantVortex.PositiveRayContinuousLp
import Mathlib.Tactic.Linarith

/-! Upgrading an absolutely continuous representative with a continuous
almost-everywhere derivative to its actual classical derivative. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialVariation

theorem primitive_hasDerivAt_positive {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (C : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => C + ∫ t in 1..y, g t) (g x) x := by
  have hi : IntervalIntegrable g volume 1 x :=
    (hg.mono (fun _ hy => lt_of_lt_of_le (lt_min zero_lt_one hx) hy.1)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right hi
    (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hg.continuousAt (isOpen_Ioi.mem_nhds hx))).const_add C

theorem hasDerivAt_of_local_ac_of_deriv_ae {f g : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : ContinuousOn g (Ioi 0)) (hd : deriv f =ᵐ[volume.restrict (Ioi 0)] g)
    {x : ℝ} (hx : 0 < x) : HasDerivAt f (g x) x := by
  have he : EqOn f (fun y : ℝ => f 1 + ∫ t in 1..y, g t) (Ioi 0) := by
    intro y hy
    have hAC : AbsolutelyContinuousOnInterval f 1 y := by
      rcases le_total 1 y with h | h
      · exact hf 1 y zero_lt_one h
      · exact (hf y 1 hy h).symm
    have hcongr : (∫ t in 1..y, deriv f t) = ∫ t in 1..y, g t :=
      intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset
          (fun _ ht => (lt_min zero_lt_one hy).trans ht.1) hd)
    linarith only [hAC.integral_deriv_eq_sub, hcongr]
  apply (primitive_hasDerivAt_positive hg (f 1) hx).congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) (fun _ hy => he hy)

end GiantVortex.RadialVariation
end
