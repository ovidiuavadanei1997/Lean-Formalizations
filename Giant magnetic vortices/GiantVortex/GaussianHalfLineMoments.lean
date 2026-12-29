module

public import GiantVortex.GaussianIntervalGapMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp

/-! Noncompact Gaussian moments obtained from uniform finite-interval estimates. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.GaussianHalfLine

/-- A nonnegative continuous tail with uniformly bounded finite integrals is integrable. -/
theorem integrableOn_and_integral_le_of_interval_bound {a B : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a)) (hpos : ∀ x ∈ Ici a, 0 ≤ f x)
    (hbound : ∀ T, a ≤ T → (∫ s in a..T, f s) ≤ B) :
    IntegrableOn f (Ici a) ∧ (∫ s in Ici a, f s) ≤ B := by
  have hfi : ∀ T : ℝ, IntegrableOn f (Ioc a T) :=
    fun T => ((hf.mono (fun _ hx => hx.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnorm : ∀ T, a ≤ T → (∫ s in a..T, ‖f s‖) = ∫ s in a..T, f s :=
    fun T hT => intervalIntegral.integral_congr (fun s hs =>
      Real.norm_of_nonneg (hpos s ((uIcc_of_le hT ▸ hs).1)))
  have hi : IntegrableOn f (Ioi a) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B a hfi tendsto_id
      ((eventually_ge_atTop a).mono (fun T hT => (hnorm T hT).trans_le (hbound T hT)))
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hi,
    integral_Ici_eq_integral_Ioi.trans_le
      (le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)
        ((eventually_ge_atTop a).mono (fun T hT => hbound T hT)))⟩

/-- Every natural gap moment is integrable, with the same bound as on finite intervals. -/
theorem polynomial_gaussian_gap_moment {c p K η : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hKη : K ≤ η) (m : ℕ) :
    IntegrableOn (fun s : ℝ =>
      (s - η) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) (Ici η) ∧
    (∫ s in Ici η, (s - η) ^ m * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - η ^ 2))) ≤
      ((m.factorial : ℝ) * (2 / (c * (1 + η))) ^ m) * ((4 / c) * (1 + η) ^ p) := by
  have hb : ∀ s ∈ Ici η, 0 < 1 + s := fun s hs =>
    add_pos_of_pos_of_nonneg zero_lt_one ((zero_le_one.trans hK).trans (hKη.trans hs))
  exact integrableOn_and_integral_le_of_interval_bound
    ((((continuousOn_id.sub continuousOn_const).pow m).mul
      ((continuousOn_const.add continuousOn_id).rpow_const
        (fun s hs => Or.inl (hb s hs).ne'))).mul
      (show Continuous (fun s : ℝ => Real.exp (-c * (s ^ 2 - η ^ 2))) by fun_prop).continuousOn)
    (fun s hs => mul_nonneg
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs) m)
        (Real.rpow_nonneg (hb s hs).le (p + 1))) (Real.exp_pos _).le)
    (fun T hT => GaussianInterval.polynomial_gaussian_tail_gap_pow_moment hc hK hp hKη hT m)

end GiantVortex.GaussianHalfLine
end
