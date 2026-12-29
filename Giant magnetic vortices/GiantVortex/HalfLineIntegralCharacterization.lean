module

public import GiantVortex.HalfLineWeightedJetBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The derivative graph on a closed half-line is characterized by the FTC. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem integral_extend_eq_sub {a : ℝ} (f g : C(Ici a, ℝ))
    (h : ∀ x : Ici a, HasDerivWithinAt (extend f) (g x) (Ici a) (x : ℝ))
    (x : Ici a) :
    ∫ t in a..(x : ℝ), extend g t = f x - f ⟨a, le_rfl⟩ := by
  have hi : ∫ t in a..(x : ℝ), extend g t = extend f (x : ℝ) - extend f a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le x.property
      (extend f).continuous.continuousOn _ ((extend g).continuous.intervalIntegrable _ _)
    exact fun t ht => ((h ⟨t, ht.1.le⟩).mono
      (fun u hu => ht.1.le.trans hu.le)).congr_deriv (extend_coe g ⟨t, ht.1.le⟩).symm
  exact hi.trans (congrArg₂ (fun u v : ℝ => u - v)
    (extend_coe f x) (extend_coe f ⟨a, le_rfl⟩))

theorem hasDerivWithinAt_of_integral_eq {a : ℝ} (f g : C(Ici a, ℝ))
    (h : ∀ x : Ici a, f x = f ⟨a, le_rfl⟩ + ∫ t in a..(x : ℝ), extend g t)
    (x : Ici a) : HasDerivWithinAt (extend f) (g x) (Ici a) (x : ℝ) := by
  have hd : HasDerivAt (fun t => f ⟨a, le_rfl⟩ + ∫ s in a..t, extend g s)
      (extend g (x : ℝ)) (x : ℝ) :=
    (intervalIntegral.integral_hasDerivAt_right
      ((extend g).continuous.intervalIntegrable _ _)
      (extend g).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (extend g).continuous.continuousAt).const_add _
  exact ((hd.congr_deriv (extend_coe g x)).hasDerivWithinAt).congr_of_mem
    (fun t ht => (extend_coe f ⟨t, ht⟩).trans (h ⟨t, ht⟩)) x.property

theorem mem_iff_integral {a : ℝ} (w0 w1 : C(Ici a, ℝ)) (z : Pair a) :
    z ∈ jetSubmodule a w0 w1 ↔
      ∀ x : Ici a, w0 x * z.fst x = w0 ⟨a, le_rfl⟩ * z.fst ⟨a, le_rfl⟩ +
        ∫ t in a..(x : ℝ), extend (w1 * z.snd.toContinuousMap) t := by
  constructor
  · exact fun hz x => (sub_eq_iff_eq_add').mp
      (integral_extend_eq_sub (w0 * z.fst.toContinuousMap) (w1 * z.snd.toContinuousMap)
        (hasDerivWithinAt_extend_of_mem hz) x).symm
  · exact fun h => ⟨extend (w0 * z.fst.toContinuousMap),
      fun x => extend_coe _ x,
      hasDerivWithinAt_of_integral_eq (w0 * z.fst.toContinuousMap)
        (w1 * z.snd.toContinuousMap) h⟩

end GiantVortex.HalfLineC1
end
