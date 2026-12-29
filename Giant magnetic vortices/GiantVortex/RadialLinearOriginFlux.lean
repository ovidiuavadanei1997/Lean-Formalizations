module

public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! A normalized linear origin bound forces zero scalar flux and controls the derivative. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem weighted_deriv_bound_of_linear_origin {f : ℝ → ℝ} {A K : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hlinear : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A * r)
    (hflux : ∀ r ∈ Ioc (0 : ℝ) 1,
      |deriv (fun s => s * deriv f s) r| ≤ K) :
    ∀ r ∈ Ioc (0 : ℝ) 1, |r * deriv f r| ≤ (K + 3 * A) * r := by
  intro x hx
  have hhalf : 0 < x / 2 := half_pos hx.1
  have hhalf_lt : x / 2 < x := half_lt_self hx.1
  have hsub : Icc (x / 2) x ⊆ Ioi (0 : ℝ) := fun r hr => hhalf.trans_le hr.1
  have hfD : DifferentiableOn ℝ f (Icc (x / 2) x) :=
    (hf.differentiableOn (by norm_num)).mono hsub
  obtain ⟨ξ, hξ, hsec⟩ := exists_deriv_eq_slope f hhalf_lt hfD.continuousOn
    (hfD.mono Ioo_subset_Icc_self)
  have hξ0 : 0 < ξ := hhalf.trans hξ.1
  have habs := (abs_sub (f x) (f (x / 2))).trans
    (add_le_add (hlinear x hx) (hlinear (x / 2) ⟨hhalf, (half_le_self hx.1.le).trans hx.2⟩))
  have hs : |f x - f (x / 2)| ≤ (3 * A) * (x - x / 2) := by
    nlinarith only [habs]
  have hξbound : |deriv f ξ| ≤ 3 * A := by
    simpa only [hsec, abs_div, abs_of_pos (sub_pos.mpr hhalf_lt)] using
      (div_le_iff₀ (sub_pos.mpr hhalf_lt)).mpr hs
  let p : ℝ → ℝ := fun r => r * deriv f r
  have hp : ContDiffOn ℝ 1 p (Ioi 0) :=
    contDiffOn_id.mul (hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num))
  have hpD : ∀ r ∈ Icc (x / 2) x, DifferentiableAt ℝ p r :=
    fun r hr => hp.differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds (hsub hr))
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le hpD
    (fun r hr => by simpa only [Real.norm_eq_abs] using hflux r ⟨hsub hr, hr.2.trans hx.2⟩)
    (convex_Icc (x / 2) x) ⟨hξ.1.le, hξ.2.le⟩ ⟨hhalf_lt.le, le_rfl⟩
  simp only [Real.norm_eq_abs] at hd
  have hdist : |x - ξ| ≤ x := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hξ.2.le)] using sub_le_self x hξ0.le
  have hdiff := hd.trans (mul_le_mul_of_nonneg_left hdist hK)
  have hprod := (mul_le_mul_of_nonneg_left hξbound hξ0.le).trans
    (mul_le_mul_of_nonneg_right hξ.2.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hA))
  have hpoint : |p ξ| ≤ 3 * A * x := by
    simpa only [p, abs_mul, abs_of_pos hξ0, mul_comm x] using hprod
  have htri : |p x| ≤ |p x - p ξ| + |p ξ| := by
    simpa only [sub_add_cancel] using abs_add_le (p x - p ξ) (p ξ)
  change |p x| ≤ (K + 3 * A) * x
  nlinarith only [htri, hdiff, hpoint]

theorem weighted_deriv_tendsto_zero_of_linear_origin {f : ℝ → ℝ} {A K : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hlinear : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A * r)
    (hflux : ∀ r ∈ Ioc (0 : ℝ) 1,
      |deriv (fun s => s * deriv f s) r| ≤ K) :
    Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0) := by
  have hbound := weighted_deriv_bound_of_linear_origin hf hA hK hlinear hflux
  have ht : Tendsto (fun r : ℝ => (K + 3 * A) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      Filter.Tendsto.const_mul (f := fun r : ℝ => r) (x := 𝓝[>] 0) (a := 0) (K + 3 * A)
        (nhdsWithin_le_nhds : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  simpa only [Real.norm_eq_abs] using hbound r hr

theorem deriv_bound_of_linear_origin_and_bounded_flux_deriv
    {f : ℝ → ℝ} {A K : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hlinear : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A * r)
    (hflux : ∀ r ∈ Ioc (0 : ℝ) 1,
      |deriv (fun s => s * deriv f s) r| ≤ K) :
    ∀ r ∈ Ioc (0 : ℝ) 1, |deriv f r| ≤ K := by
  let p : ℝ → ℝ := fun r => r * deriv f r
  have hp : ContDiffOn ℝ 1 p (Ioi 0) :=
    contDiffOn_id.mul (hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num))
  have hpD : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ p r :=
    fun r hr => hp.differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hpc : ContinuousOn (deriv p) (Ioi 0) :=
    hp.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hzero : Tendsto p (𝓝[>] 0) (𝓝 0) :=
    weighted_deriv_tendsto_zero_of_linear_origin hf hA hK hlinear hflux
  intro u hu
  have hconst : IntegrableOn (fun _ : ℝ => K) (Ioc 0 u) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hm : AEStronglyMeasurable (deriv p) (volume.restrict (Ioc 0 u)) :=
    (hpc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hevery : ∀ᵐ x ∂volume.restrict (Ioc 0 u), ‖deriv p x‖ ≤ K :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun x hx => by
      simpa only [Real.norm_eq_abs] using hflux x ⟨hx.1, hx.2.trans hu.2⟩)
  have hi : IntervalIntegrable (deriv p) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr (hconst.mono' hm hevery)
  have hFTC := integral_zero_to_of_hasDerivAt hu.1
    (fun x hx => (hpD x hx.1).hasDerivAt) hi hzero
  have hisub : uIoc (0 : ℝ) u ⊆ Ioc (0 : ℝ) 1 := by
    simpa only [uIoc_of_le hu.1.le] using (Ioc_subset_Ioc le_rfl hu.2)
  have hIB := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := deriv p) (a := 0) (b := u) (C := K)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hflux x (hisub hx))
  rw [hFTC, sub_zero] at hIB
  simp only [Real.norm_eq_abs, sub_zero, p, abs_mul, abs_of_pos hu.1] at hIB
  exact (mul_le_mul_iff_right₀ hu.1).mp (by simpa only [mul_comm u] using hIB)

end GiantVortex.RadialOrigin
end
