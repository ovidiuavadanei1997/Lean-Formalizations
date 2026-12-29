module

public import GiantVortex.RadialCapBasic
public import GiantVortex.Frozen.RadialAdmissibleV1
import Mathlib.Tactic.Positivity

/-! The actual scalar cap preserves every field of radial admissibility. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCap

theorem gradient_cap_le {r p q : ℝ} (hr : 0 ≤ r) (h : |q| ≤ |p|) : r * q ^ 2 ≤ r * p ^ 2 := by
  simpa only [sq_abs] using
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg q) (abs_nonneg p)).mpr h) hr

theorem coupling_cap_le (n a φ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    n ^ 2 / r * a ^ 2 * (min φ 1) ^ 2 ≤ n ^ 2 / r * a ^ 2 * φ ^ 2 :=
  mul_le_mul_of_nonneg_left (cap_sq_le φ) (mul_nonneg (div_nonneg (sq_nonneg n) hr) (sq_nonneg a))

theorem potential_cap_le {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (φ : ℝ) :
    β / 2 * r * (1 - (min φ 1) ^ 2) ^ 2 ≤ β / 2 * r * (1 - φ ^ 2) ^ 2 :=
  mul_le_mul_of_nonneg_left (cap_potential_le φ) (mul_nonneg (div_nonneg hβ (by norm_num)) hr)

theorem admissible_cap_scalar {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hβ : 0 ≤ β) (hU : RadialAdmissible n β U) :
    RadialAdmissible n β (fun r => min (U.1 r) 1, U.2) := by
  rcases hU with ⟨hφ, ha, hlocal, hnonneg, hφ0, ha0, hφInf, haInf, hM, hG, hC, hP⟩
  have hcφ : ContinuousOn (fun r => min (U.1 r) 1) (Ioi 0) :=
    (continuous_id.min continuous_const).comp_continuousOn hφ
  have hdLp : ∀ a b : ℝ, 0 < a → a ≤ b →
      MemLp (deriv (fun r => min (U.1 r) 1)) 2 (volume.restrict (Icc a b)) :=
    fun a b hA hAB => cap_deriv_memLp_two_Icc hAB (hlocal a b hA hAB).1 (hlocal a b hA hAB).2.2.2.1
  have hdMeas := (RadialH1Ordinary.locallyIntegrableOn_of_local_l2_positive hdLp).aestronglyMeasurable
  have hnz : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun _ hr => ne_of_gt hr
  refine ⟨hcφ, ha, ?_, ?_, ?_, ha0, ?_, haInf, hM, ?_, ?_, ?_⟩
  · intro a b hA hAB
    exact ⟨cap_absolutelyContinuousOnInterval (hlocal a b hA hAB).1,
      (hlocal a b hA hAB).2.1, cap_memLp_two_Icc hAB (hlocal a b hA hAB).1,
      hdLp a b hA hAB, (hlocal a b hA hAB).2.2.2.2⟩
  · exact fun r hr => ⟨le_min (hnonneg r hr).1 zero_le_one, (hnonneg r hr).2⟩
  · simpa only [min_eq_left zero_le_one] using hφ0.min (tendsto_const_nhds (x := (1 : ℝ)))
  · simpa only [min_self] using hφInf.min (tendsto_const_nhds (x := (1 : ℝ)))
  · apply hG.mono_nonneg ((continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul (hdMeas.pow 2))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (le_of_lt hr) (sq_nonneg _)
    · filter_upwards [cap_deriv_le_ae_positive (fun a b hA hAB => (hlocal a b hA hAB).1),
        ae_restrict_mem measurableSet_Ioi] with r hd hr
      exact gradient_cap_le (le_of_lt hr) hd
  · apply hC.mono_nonneg
      ((((continuousOn_const.div continuousOn_id hnz).mul (ha.pow 2)).mul (hcφ.pow 2)).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hr)) (sq_nonneg _)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact coupling_cap_le (n : ℝ) (U.2 r) (U.1 r) (le_of_lt hr)
  · apply hP.mono_nonneg
      (((continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.sub (hcφ.pow 2)).pow 2)).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (mul_nonneg (div_nonneg hβ (by norm_num)) (le_of_lt hr)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact potential_cap_le hβ (le_of_lt hr) (U.1 r)

end GiantVortex.RadialCap
end
