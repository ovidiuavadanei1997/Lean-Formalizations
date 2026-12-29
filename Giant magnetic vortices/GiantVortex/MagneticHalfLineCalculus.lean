module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal noncompact magnetic Green integral on a closed positive ray. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.MagneticHalfLine

/-- The tail primitive has its genuine one-sided derivative at the matching point. -/
theorem tail_hasDerivWithinAt {K x : ℝ} {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici K)) (hi : IntegrableOn F (Ici K)) (hx : K ≤ x) :
    HasDerivWithinAt (fun y : ℝ => ∫ s in Ici y, F s) (-F x) (Ici K) x := by
  have : Fact (x ∈ Icc K (x + 1)) := ⟨hx, le_add_of_nonneg_right zero_le_one⟩
  have hp : HasDerivWithinAt (fun y : ℝ => ∫ s in K..y, F s) (F x) (Ici K) x :=
    (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc K (x + 1))
      ((hc.mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc hx)
      ((hc.mono (fun _ hy => hy.1)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      ((hc x hx).mono (fun _ hy => hy.1))).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one x))))
  exact (hp.const_sub (∫ s in Ici K, F s)).congr_of_mem
    (fun y hy => by linarith only [(intervalIntegral.integral_Ici_sub_Ici' hi
      (hi.mono_set (Ici_subset_Ici.mpr hy)))]) hx

/-- A finite first moment suffices for absolute convergence of the Green integral. -/
theorem green_integrable {K x : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ici K))
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K)) (hx : K ≤ x) :
    IntegrableOn (fun s : ℝ => (s - x) * F s) (Ici x) := by
  exact ((hm.mono_set (Ici_subset_Ici.mpr hx)).sub
    ((hi.mono_set (Ici_subset_Ici.mpr hx)).const_mul x)).congr_fun
      (fun s _ => (sub_mul s x (F s)).symm) measurableSet_Ici

/-- The literal Green integral splits into its first and zeroth moments. -/
theorem green_eq_moments {K x : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ici K))
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K)) (hx : K ≤ x) :
    (∫ s in Ici x, (s - x) * F s) =
      (∫ s in Ici x, s * F s) - x * (∫ s in Ici x, F s) := by
  simp only [sub_mul, integral_sub (hm.mono_set (Ici_subset_Ici.mpr hx))
    ((hi.mono_set (Ici_subset_Ici.mpr hx)).const_mul x), integral_const_mul]

/-- The first Green jet is the negative tail primitive, including at K. -/
theorem green_hasDerivWithinAt {K x : ℝ} {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici K)) (hi : IntegrableOn F (Ici K))
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K)) (hx : K ≤ x) :
    HasDerivWithinAt (fun y : ℝ => ∫ s in Ici y, (s - y) * F s)
      (-(∫ s in Ici x, F s)) (Ici K) x := by
  have hd := (tail_hasDerivWithinAt (continuousOn_id.mul hc) hm hx).sub
    ((hasDerivWithinAt_id x (Ici K)).mul (tail_hasDerivWithinAt hc hi hx))
  exact (hd.congr_deriv (by
    simp only [Pi.mul_apply, id_eq]
    ring)).congr_of_mem
    (fun y hy => green_eq_moments hi hm hy) hx

/-- The second Green jet is precisely the forcing, including at K. -/
theorem greenJet_hasDerivWithinAt {K x : ℝ} {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici K)) (hi : IntegrableOn F (Ici K)) (hx : K ≤ x) :
    HasDerivWithinAt (fun y : ℝ => -(∫ s in Ici y, F s)) (F x) (Ici K) x := by
  exact (tail_hasDerivWithinAt hc hi hx).neg.congr_deriv (neg_neg _)

/-- On a positive tail the absolute Green response is controlled by the first moment. -/
theorem abs_green_le_moment_tail {K x : ℝ} {F : ℝ → ℝ}
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K))
    (hx : K ≤ x) (hx0 : 0 ≤ x) :
    |∫ s in Ici x, (s - x) * F s| ≤ ∫ s in Ici x, |s * F s| := by
  have hbound : ∀ s ∈ Ici x, |(s - x) * F s| ≤ |s * F s| := by
    intro s hs
    simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonneg (hx0.trans hs)] using
        mul_le_mul_of_nonneg_right (sub_le_self s hx0) (abs_nonneg (F s))
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
    (f := fun s : ℝ => (s - x) * F s)
    (hm.mono_set (Ici_subset_Ici.mpr hx)).abs
    ((ae_restrict_mem measurableSet_Ici).mono
      (fun s hs => by simpa only [Real.norm_eq_abs] using hbound s hs))

/-- The first moment forces the literal Green integral to vanish at infinity. -/
theorem green_tendsto_zero {K : ℝ} {F : ℝ → ℝ}
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K)) :
    Tendsto (fun x : ℝ => ∫ s in Ici x, (s - x) * F s) atTop (𝓝 0) := by
  exact squeeze_zero_norm'
    (((eventually_ge_atTop K).and (eventually_ge_atTop 0)).mono
      (fun x hx => by simpa only [Real.norm_eq_abs, id_eq] using
        abs_green_le_moment_tail hm hx.1 hx.2))
    (tendsto_integral_Ici_zero (f := fun s : ℝ => |s * F s|) tendsto_id)

/-- A constant closed-ray solution with zero limit is zero at every point. -/
theorem zero_of_hasDerivWithinAt_zero_of_tendsto {K : ℝ} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt f 0 (Ici K) x)
    (hl : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : K ≤ x) : f x = 0 := by
  have heq : ∀ y ∈ Ici K, f y = f x := by
    intro y hy
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun _ : ℝ => (0 : ℝ)) (C := 0) hd
        (fun _ _ => by simp only [norm_zero, le_rfl]) (convex_Ici K) hx hy)))
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono
      (fun y hy => (heq y hy).symm))) hl

/-- Every raw solution with both zero limits is the literal noncompact Green response. -/
theorem eq_green_of_solution {K : ℝ} {F u up : ℝ → ℝ}
    (hc : ContinuousOn F (Ici K)) (hi : IntegrableOn F (Ici K))
    (hm : IntegrableOn (fun s : ℝ => s * F s) (Ici K))
    (hu : ∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x)
    (hup : ∀ x ∈ Ici K, HasDerivWithinAt up (F x) (Ici K) x)
    (hul : Tendsto u atTop (𝓝 0)) (hupl : Tendsto up atTop (𝓝 0)) :
    ∀ x ∈ Ici K, u x = (∫ s in Ici x, (s - x) * F s) ∧
      up x = -(∫ s in Ici x, F s) := by
  have hjl : Tendsto (fun x : ℝ => -(∫ s in Ici x, F s)) atTop (𝓝 0) := by
    simpa only [id_eq, neg_zero] using (tendsto_integral_Ici_zero (f := F) tendsto_id).neg
  have hp : ∀ x ∈ Ici K, up x = -(∫ s in Ici x, F s) := fun x hx =>
    sub_eq_zero.mp (zero_of_hasDerivWithinAt_zero_of_tendsto
      (fun y hy => ((hup y hy).sub (greenJet_hasDerivWithinAt hc hi hy)).congr_deriv (sub_self _))
      (by simpa only [sub_self, Pi.sub_def] using hupl.sub hjl) hx)
  exact fun x hx => ⟨sub_eq_zero.mp (zero_of_hasDerivWithinAt_zero_of_tendsto
    (fun y hy => ((hu y hy).sub (green_hasDerivWithinAt hc hi hm hy)).congr_deriv
      (sub_eq_zero.mpr (hp y hy)))
    (by simpa only [sub_self, Pi.sub_def] using hul.sub (green_tendsto_zero hm)) hx), hp x hx⟩

end GiantVortex.MagneticHalfLine
end
