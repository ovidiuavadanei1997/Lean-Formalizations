module

public import GiantVortex.IntervalJetCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The intrinsic C¹ derivative graph on a closed interval is closed. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem integral_extend_eq_sub {a b : ℝ} (hab : a ≤ b) (f g : C(Icc a b, ℝ))
    (hd : ∀ x : Icc a b, HasDerivWithinAt (IccExtend hab f) (g x) (Icc a b) (x:ℝ))
    (x : Icc a b) :
    (∫ t in a..(x:ℝ), IccExtend hab g t) = f x-f ⟨a,le_rfl,hab⟩ := by
  have hi : (∫ t in a..(x:ℝ), IccExtend hab g t) = IccExtend hab f x-IccExtend hab f a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le x.property.1
      f.continuous.Icc_extend'.continuousOn
      (fun t ht => (((hd ⟨t, ht.1.le, ht.2.le.trans x.property.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le x.property.2))).congr_deriv
          (IccExtend_of_mem hab g ⟨ht.1.le, ht.2.le.trans x.property.2⟩).symm).hasDerivWithinAt)
      (g.continuous.Icc_extend'.intervalIntegrable _ _)
  exact hi.trans (congrArg₂ (fun u v:ℝ => u-v)
    (IccExtend_of_mem hab f x.property) (IccExtend_of_mem hab f ⟨le_rfl,hab⟩))

theorem hasDerivWithinAt_of_integral_eq {a b : ℝ} (hab : a ≤ b) (f g : C(Icc a b, ℝ))
    (h : ∀ x : Icc a b, f x = f ⟨a,le_rfl,hab⟩+∫ t in a..(x:ℝ), IccExtend hab g t)
    (x : Icc a b) : HasDerivWithinAt (IccExtend hab f) (g x) (Icc a b) (x:ℝ) := by
  have hd : HasDerivAt (fun t => f ⟨a,le_rfl,hab⟩+∫ s in a..t, IccExtend hab g s)
      (IccExtend hab g x) (x:ℝ) :=
    (intervalIntegral.integral_hasDerivAt_right
      (g.continuous.Icc_extend'.intervalIntegrable _ _)
      g.continuous.Icc_extend'.aestronglyMeasurable.stronglyMeasurableAtFilter
      g.continuous.Icc_extend'.continuousAt).const_add _
  exact ((hd.congr_deriv (IccExtend_of_mem hab g x.property)).hasDerivWithinAt).congr_of_mem
    (fun t ht => (IccExtend_of_mem hab f ht).trans (h ⟨t,ht⟩)) x.property

theorem mem_iff_integral {a b : ℝ} (hab : a ≤ b) (z : Pair a b) :
    z ∈ jetSubmodule a b ↔ ∀ x : Icc a b,
      z.1 x = z.1 ⟨a,le_rfl,hab⟩+∫ t in a..(x:ℝ), IccExtend hab z.2 t := by
  exact ⟨fun hz x => (sub_eq_iff_eq_add').mp
      (integral_extend_eq_sub hab z.1 z.2
        (hasDerivWithinAt_IccExtend_value hab (⟨z,hz⟩ : Jet a b)) x).symm,
    fun h => ⟨IccExtend hab z.1, fun x => IccExtend_of_mem hab z.1 x.property,
      hasDerivWithinAt_of_integral_eq hab z.1 z.2 h⟩⟩

theorem continuous_integral_extend {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    Continuous (fun f : C(Icc a b, ℝ) => ∫ t in x..y, IccExtend hab f t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_eval.comp (continuous_fst.prodMk
    ((show Continuous (projIcc a b hab) from continuous_projIcc).comp continuous_snd))

theorem isClosed_jetSubmodule {a b : ℝ} (hab : a ≤ b) :
    IsClosed (jetSubmodule a b : Set (Pair a b)) := by
  have hset : (jetSubmodule a b : Set (Pair a b)) =
      ⋂ x : Icc a b, {z : Pair a b | z.1 x = z.1 ⟨a,le_rfl,hab⟩+
        ∫ t in a..(x:ℝ), IccExtend hab z.2 t} := Set.ext (fun z => by
          simpa only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq] using mem_iff_integral hab z)
  rw [hset]
  exact isClosed_iInter (fun x => isClosed_eq
    ((ContinuousMap.evalCLM ℝ x).continuous.comp continuous_fst)
    (((ContinuousMap.evalCLM ℝ (⟨a,le_rfl,hab⟩:Icc a b)).continuous.comp continuous_fst).add
      ((continuous_integral_extend hab a x).comp continuous_snd)))

end GiantVortex.IntervalC1
end
