module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

public section

open Set MeasureTheory Filter
open scoped Topology

namespace GiantVortex.RadialH1Ordinary

/-- An L2 weak-derivative candidate produces an actual AC primitive and its
almost-everywhere classical derivative. This does not identify a given H1 class
with the primitive. That requires the separate weak derivative argument. -/
theorem l2_primitive_ac_and_ae_derivative {g : ℝ → ℝ} {a b c C : ℝ}
    (hab : a ≤ b) (hc : c ∈ Icc a b)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    AbsolutelyContinuousOnInterval (fun x : ℝ => C + ∫ t in c..x, g t) a b ∧
      ∀ᵐ x : ℝ, x ∈ Icc a b →
        HasDerivAt (fun y : ℝ => C + ∫ t in c..y, g t) (g x) x := by
  have hL1 : IntegrableOn g (Icc a b) := hg.integrable (by norm_num)
  have hi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hL1.mono_set Ioc_subset_Icc_self)
  have hc' : c ∈ uIcc a b := by simpa only [uIcc_of_le hab] using hc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) a b :=
    (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨hconst.fun_add (hi.absolutelyContinuousOnInterval_intervalIntegral hc'), ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hxmem
  have hx' : x ∈ uIcc a b := by simpa only [uIcc_of_le hab] using hxmem
  simpa only [zero_add] using (hasDerivAt_const x C).fun_add (hx hx' c hc')

/-- Integration by parts identifies the weak derivative of the primitive.
The AC input is only the test function, never the unknown Sobolev profile. -/
theorem l2_primitive_test_identity {g ψ : ℝ → ℝ} {a b c C : ℝ}
    (hab : a ≤ b) (hc : c ∈ Icc a b)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hψ : AbsolutelyContinuousOnInterval ψ a b) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ x in a..b, (C + ∫ t in c..x, g t) * deriv ψ x) =
      -(∫ x in a..b, g x * ψ x) := by
  have hreg := l2_primitive_ac_and_ae_derivative (C := C) hab hc hg
  have hparts := hreg.1.integral_mul_deriv_eq_deriv_mul hψ
  have heq : (∫ x in a..b, deriv (fun y : ℝ => C + ∫ t in c..y, g t) x * ψ x) =
      ∫ x in a..b, g x * ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hreg.2] with x hx hxmem
    have hxI : x ∈ Icc a b := by
      rw [uIoc_of_le hab] at hxmem
      exact ⟨hxmem.1.le, hxmem.2⟩
    rw [(hx hxI).deriv]
  simpa only [hψa, hψb, mul_zero, sub_self, zero_sub, heq] using hparts

/-- Continuous representatives of the same ae class agree on the open domain.
No assertion is made about the pointwise values of the arbitrary representative f. -/
theorem continuous_representatives_eqOn {U : Set ℝ} {u v f : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (huf : u =ᵐ[volume.restrict U] f) (hvf : v =ᵐ[volume.restrict U] f) :
    EqOn u v U :=
  Measure.eqOn_open_of_ae_eq (huf.trans hvf.symm) hU hu hv

/-- Local AC representatives glue on a nondegenerate closed overlap, including
both endpoints. Equality almost everywhere alone is insufficient on a singleton. -/
theorem ac_representatives_eqOn_overlap {u v : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (huv : u =ᵐ[volume.restrict (Icc a b)] v) : EqOn u v (Icc a b) := by
  apply Measure.eqOn_Icc_of_ae_eq volume hab.ne huv
  · simpa only [uIcc_of_le hab.le] using hu.continuousOn
  · simpa only [uIcc_of_le hab.le] using hv.continuousOn

/-- Closed pointwise bounds pass from ae membership to a continuous
representative on an open domain. This supplies positivity and trace bounds. -/
theorem continuousOn_mem_closed_of_ae {U S : Set ℝ} {u : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hS : IsClosed S)
    (hmem : ∀ᵐ x : ℝ ∂volume.restrict U, u x ∈ S) : ∀ x ∈ U, u x ∈ S := by
  have hnull : volume (U ∩ {x | u x ∉ S}) = 0 := by
    have h := (ae_restrict_iff' hU.measurableSet).1 hmem
    simpa only [ae_iff, Classical.not_imp, Set.inter_def, Set.mem_ofPred_eq] using h
  have hopen : IsOpen (U ∩ {x | u x ∉ S}) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hU.mem_nhds hx.1) ?_
    exact (hu.continuousAt (hU.mem_nhds hx.1)) (hS.isOpen_compl.mem_nhds hx.2)
  have hempty : U ∩ {x | u x ∉ S} = ∅ := hopen.eq_empty_of_measure_zero hnull
  intro x hx
  by_contra hxnot
  have hbad : x ∈ U ∩ {x | u x ∉ S} := ⟨hx, hxnot⟩
  exact Set.notMem_empty x (hempty ▸ hbad)

end GiantVortex.RadialH1Ordinary

end
