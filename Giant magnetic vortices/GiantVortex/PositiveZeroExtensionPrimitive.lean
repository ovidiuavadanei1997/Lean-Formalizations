module

public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem

/-! A zero-trace positive-ray function is the primitive of its zero-extended derivative. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.IntervalCalculus

theorem integral_indicator_deriv_from_zero {f d : ℝ → ℝ} {R r : ℝ}
    (hr : r ≤ R) (hd : ∀ x ∈ Ioc 0 R, HasDerivAt f (d x) x)
    (hi : IntegrableOn d (Ioc 0 R)) (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    (∫ x in (0 : ℝ)..r, (Ioc 0 R).indicator d x) = if 0 < r then f r else 0 := by
  by_cases hr0 : 0 < r
  · calc
      _ = ∫ x in (0 : ℝ)..r, d x :=
        intervalIntegral.integral_congr_Ioo_of_le hr0.le
          (fun x hx => indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx.1, hx.2.le.trans hr⟩) d)
      _ = if 0 < r then f r else 0 := by
        simpa only [ite_eq_left hr0, sub_zero] using
          RadialOrigin.integral_zero_to_of_hasDerivAt hr0
            (fun x hx => hd x ⟨hx.1, hx.2.trans hr⟩)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mpr
              (hi.mono_set (Ioc_subset_Ioc le_rfl hr))) hzero
  · rw [ite_eq_right hr0]
    apply intervalIntegral.integral_zero_ae
    filter_upwards with x hx
    rw [uIoc_of_ge (le_of_not_gt hr0)] at hx
    exact indicator_of_notMem (show x ∉ Ioc 0 R from fun h => not_lt_of_ge hx.2 h.1) d

end GiantVortex.IntervalCalculus
end
