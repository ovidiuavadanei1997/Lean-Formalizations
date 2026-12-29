module

public import GiantVortex.IntervalContinuousLp

/-! The finite-interval L² bound with its explicit square-root length factor. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem norm_lp_two_le_of_ae_bound (hab : a < b)
    (f : Lp F 2 (volume.restrict (Icc a b))) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (Icc a b), ‖f x‖ ≤ M) :
    ‖f‖ ≤ Real.sqrt (b - a) * M := by
  have h := Lp.norm_le_of_ae_bound hM hf
  change ‖f‖ ≤ ((volume.restrict (Icc a b)).real univ) ^ (2 : ℝ)⁻¹ * M at h
  simpa only [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab.le,
    Real.sqrt_eq_rpow, one_div] using h

/-- A continuous ambient function, restricted to its L² class on the interval. -/
def continuousOnToLp (hab : a < b) (f : ℝ → F) (hf : ContinuousOn f (Icc a b)) :
    Lp F 2 (volume.restrict (Icc a b)) :=
  continuousToLp hab 2 ⟨fun x => f x, hf.domRestrict⟩

omit [CompleteSpace F] in
theorem coeFn_continuousOnToLp (hab : a < b) (f : ℝ → F) (hf : ContinuousOn f (Icc a b)) :
    continuousOnToLp hab f hf =ᵐ[volume.restrict (Icc a b)] f := by
  filter_upwards [coeFn_continuousToLp hab 2 ⟨fun x => f x, hf.domRestrict⟩,
    ae_restrict_mem measurableSet_Icc] with x hx hm
  exact hx.trans (extend_apply hab _ ⟨x, hm⟩)

omit [CompleteSpace F] in
theorem norm_continuousOnToLp_le (hab : a < b) (f : ℝ → F)
    (hf : ContinuousOn f (Icc a b)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    ‖continuousOnToLp hab f hf‖ ≤ Real.sqrt (b - a) * M := by
  apply norm_lp_two_le_of_ae_bound hab _ hM
  filter_upwards [coeFn_continuousOnToLp hab f hf, ae_restrict_mem measurableSet_Icc] with x hx hm
  exact hx ▸ hb x hm

end GiantVortex.IntervalH2Analysis
end
