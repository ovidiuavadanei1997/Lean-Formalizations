module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import GiantVortex.PositiveRayContinuousLp
import GiantVortex.PositiveRayLocalAE
import GiantVortex.RadialDirectWeakDerivatives

/-! Compactness for a radial profile with weighted derivative energy. -/

public section
open MeasureTheory Set Filter Topology
namespace GiantVortex.RadialDirect

/-- Recover a pointwise limit from the limiting value at radius one and a weak
derivative limit. The limit has local H¹ regularity on the open ray and its weighted
derivative energy is bounded by the limiting energy. -/
theorem weighted_compactness {w : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {b L : ℝ}
    (hw : ContinuousOn w (Ioi 0)) (hp : ∀ r ∈ Ioi (0 : ℝ), 0 < w r)
    (ha : ∀ i, ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval (f i) A B)
    (hi : ∀ i, IntegrableOn (fun r => w r * (deriv (f i) r) ^ 2) (Ioi 0))
    (hb : Tendsto (fun i => f i 1) atTop (𝓝 b))
    (hl : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), w r * (deriv (f i) r) ^ 2) atTop (𝓝 L)) :
    ∃ g : ℝ → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ r ∈ Ioi (0 : ℝ), Tendsto (fun i => f (σ i) r) atTop (𝓝 (g r))) ∧
      ContinuousOn g (Ioi 0) ∧
      (∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval g A B ∧
        MemLp g 2 (volume.restrict (Icc A B)) ∧ MemLp (deriv g) 2 (volume.restrict (Icc A B))) ∧
      IntegrableOn (fun r => w r * (deriv g r) ^ 2) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), w r * (deriv g r) ^ 2) ≤ L := by
  obtain ⟨d, hd, hdi, hle, σ, hσ, ht⟩ :=
    exists_subsequence_weighted_derivatives (f := f) hw hp hi hl
  let g := fun r => b + ∫ t in 1..r, d t
  obtain ⟨hac, hc, hder⟩ := RadialH1Ordinary.local_l2_primitive_regularity hd b
  have he : deriv g =ᵐ[volume.restrict (Ioi 0)] d := by
    apply RadialVariation.ae_positive_of_ae_compact
    intro A B hA hAB
    filter_upwards [hder A B hA hAB] with r hr hmem
    exact (hr hmem).deriv
  have henergy : (fun r => w r * d r ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => w r * (deriv g r) ^ 2) := by
    filter_upwards [he] with r hr
    rw [hr]
  refine ⟨g, σ, hσ, ?_, hc, ?_, hdi.integrable.congr henergy,
    (integral_congr_ae henergy).symm.trans_le hle⟩
  · intro r hr
    apply ((hb.comp hσ.tendsto_atTop).add (ht r hr)).congr'
    filter_upwards with i
    have hfr : AbsolutelyContinuousOnInterval (f (σ i)) 1 r := by
      rcases le_total 1 r with h | h
      · exact ha _ _ _ zero_lt_one h
      · exact (ha _ _ _ hr h).symm
    rw [hfr.integral_deriv_eq_sub, Function.comp_apply, add_sub_cancel]
  intro A B hA hAB
  have hs : Icc A B ⊆ Ioi (0 : ℝ) := fun _ hx => hA.trans_le hx.1
  exact ⟨hac A B hA hAB, RadialVariation.local_memLp_two_of_continuousOn hc A B hA hAB,
    (hd A B hA hAB).ae_eq (ae_restrict_of_ae_restrict_of_subset hs he.symm)⟩

end GiantVortex.RadialDirect
end
