module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lower semicontinuity of the nonnegative interaction and potential energies
under pointwise convergence of the two continuous representatives. -/

public section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GiantVortex.RadialDirect

theorem density_fatou {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hi : ∀ i, IntegrableOn (F i) (Ioi 0)) (hn : ∀ i, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ F i r)
    (ht : ∀ r ∈ Ioi (0 : ℝ), Tendsto (fun i => F i r) atTop (𝓝 (f r)))
    (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), F i r) atTop (𝓝 L)) :
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) ≤ L := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hn' (i : ℕ) : 0 ≤ᵐ[μ] F i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hn i r hr
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ge_of_tendsto' (ht r hr) (fun i => hn i r hr)
  have hl0 : 0 ≤ L := ge_of_tendsto' hl (fun i => integral_nonneg_of_ae (hn' i))
  have he : Tendsto (fun i => ∫⁻ r, ENNReal.ofReal (F i r) ∂μ) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal hl).congr' (Eventually.of_forall fun i =>
      ofReal_integral_eq_lintegral_ofReal (hi i) (hn' i))
  have hb : (∫⁻ r, ENNReal.ofReal (f r) ∂μ) ≤ ENNReal.ofReal L := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) (μ := μ)
      (f := fun i r => ENNReal.ofReal (F i r))
      (fun i => (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)).trans_eq he.liminf_eq)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (ENNReal.tendsto_ofReal (ht r hr)).liminf_eq.symm
  have hmeas : AEMeasurable (fun r => ENNReal.ofReal (f r)) μ :=
    (hc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
  have hint : Integrable f μ := by
    apply (integrable_toReal_of_lintegral_ne_top hmeas
      (ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top))).congr
    filter_upwards [hf] with r hr
    exact ENNReal.toReal_ofReal hr
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hl0).mp
    ((ofReal_integral_eq_lintegral_ofReal hint hf).trans_le hb)⟩

end GiantVortex.RadialDirect
end
