module

public import GiantVortex.RadialMagneticMonotonicity
public import GiantVortex.PositiveEndpointDerivativeLimit
public import GiantVortex.RadialCapAdmissible
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite origin limit for a'/u follows from finite coupling energy. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem magnetic_source_integrable_near_zero {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U) :
    ∃ A : ℝ, 0 < A ∧ IntervalIntegrable (fun r => 2 * U.2 r * U.1 r ^ 2 / r) volume 0 A := by
  rcases hU with ⟨hφ, ha, _, hnonneg, _, ha0, _, _, _, _, hC, _⟩
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < U.2 r :=
    ha0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨A, hA, hhalf⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  refine ⟨A, hA, (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mpr ?_⟩
  have hGCont : ContinuousOn (fun r => 2 * U.2 r * U.1 r ^ 2 / r) (Ioc 0 A) :=
    (((continuousOn_const.mul ha).mul (hφ.pow 2)).div continuousOn_id
      (fun _ hr => ne_of_gt hr)).mono Ioc_subset_Ioi_self
  apply ((hC.mono_set Ioc_subset_Ioi_self).const_mul 4).mono_nonneg
    (hGCont.aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hnonneg r hr.1).2) (sq_nonneg _)) hr.1.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have haHalf : (1 / 2 : ℝ) ≤ U.2 r := (hhalf hr).le
    have hsmall : 2 * U.2 r ≤ 4 * U.2 r ^ 2 := by
      nlinarith only [haHalf, sq_nonneg (U.2 r - 1 / 2)]
    have hlarge : 4 * U.2 r ^ 2 ≤ 4 * (n : ℝ) ^ 2 * U.2 r ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hn2 (sq_nonneg (U.2 r))]
    calc
      2 * U.2 r * U.1 r ^ 2 / r = (2 * U.2 r) * (U.1 r ^ 2 / r) := by ring
      _ ≤ (4 * (n : ℝ) ^ 2 * U.2 r ^ 2) * (U.1 r ^ 2 / r) :=
        mul_le_mul_of_nonneg_right (hsmall.trans hlarge) (div_nonneg (sq_nonneg _) hr.1.le)
      _ = 4 * ((n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2) := by ring

theorem exists_weighted_deriv_limit_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ c : ℝ, Tendsto (fun r => r⁻¹ * deriv U.2 r) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨A, hA, hInt⟩ := magnetic_source_integrable_near_zero hn hU
  exact exists_limit_at_zero_of_integrable_derivative hA
    (((continuousOn_const.mul hU.2.1).mul (hU.1.pow 2)).div continuousOn_id
      (fun _ hr => ne_of_gt hr))
    (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).2 hInt

theorem zero_limit_le_of_monotone {g : ℝ → ℝ} {c : ℝ}
    (hg : MonotoneOn g (Ioi 0)) (hc : Tendsto g (𝓝[>] 0) (𝓝 c))
    {x : ℝ} (hx : 0 < x) : c ≤ g x := by
  apply le_of_tendsto hc
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact hg hy.1 hx hy.2.le

theorem exists_negative_weighted_deriv_limit_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ c : ℝ, c < 0 ∧ Tendsto (fun r => r⁻¹ * deriv U.2 r) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_weighted_deriv_limit_of_minimum hn hU hmin
  have hg := (magnetic_monotonicity_of_minimum hn hU hmin).1
  have haC2 := (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).1
  obtain ⟨_, ha, _, _, _, ha0, _, haInf, _⟩ := hU
  refine ⟨c, ?_, hc⟩
  by_contra h
  have hc0 : 0 ≤ c := le_of_not_gt h
  have haMono : MonotoneOn U.2 (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ha
      ((haC2.differentiableOn (by norm_num)).mono interior_subset)
    intro x hx
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr (interior_subset hx))).mp
      (by simpa only [mul_zero] using hc0.trans (zero_limit_le_of_monotone hg hc (interior_subset hx)))
  have haNonpos (x : ℝ) (hx : 0 < x) : U.2 x ≤ 0 :=
    ge_of_tendsto haInf ((eventually_ge_atTop x).mono fun y hy =>
      haMono hx (lt_of_lt_of_le hx hy) hy)
  have hbad : (1 : ℝ) ≤ 0 := le_of_tendsto ha0
    (Filter.mem_of_superset self_mem_nhdsWithin fun x hx => haNonpos x hx)
  norm_num at hbad

end GiantVortex.RadialMagnetic
end
