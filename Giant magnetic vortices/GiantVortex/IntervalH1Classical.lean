module

public import GiantVortex.IntervalH1Basic
public import GiantVortex.IntervalL2Bound
public import GiantVortex.IntervalH2ACJets

/-! Classical functions and their literal derivatives in the full weak H¹ space. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH1Analysis
open IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- The value and actual derivative give a genuine weak H¹ element. -/
def ofC1 (hab : a < b) (f g : ℝ → F) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    IntervalH1 F a b :=
  ⟨WithLp.toLp 2 ![continuousOnToLp hab f hf.continuousOn, continuousOnToLp hab g hg], by
    intro φ hφ _hc hs
    refine IntervalH2Analysis.weak_identity_of_ac hab _ _ (u := f) ?_ ?_ ?_ φ hφ hs
    · exact (show ContDiffOn ℝ 1 f (uIcc a b) from (uIcc_of_le hab.le).symm ▸ hf).absolutelyContinuousOnInterval
    · exact coeFn_continuousOnToLp hab f hf.continuousOn
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (coeFn_continuousOnToLp hab g hg)]
        with x he hx
      change HasDerivAt f (continuousOnToLp hab g hg x) x
      rw [he ((uIcc_of_le hab.le) ▸ hx)]
      exact hd x ((uIcc_of_le hab.le) ▸ hx)⟩

@[simp] theorem component_ofC1_zero (hab : a < b) (f g : ℝ → F)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    component 0 (ofC1 hab f g hf hg hd) = continuousOnToLp hab f hf.continuousOn := rfl

@[simp] theorem component_ofC1_one (hab : a < b) (f g : ℝ → F)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    component 1 (ofC1 hab f g hf hg hd) = continuousOnToLp hab g hg := rfl

/-- The usual H¹ bound from uniform bounds for the value and its first derivative. -/
theorem norm_ofC1_le (hab : a < b) (f g : ℝ → F)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfm : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) (hgn : ∀ x ∈ Icc a b, ‖g x‖ ≤ N) :
    ‖ofC1 hab f g hf hg hd‖ ≤ Real.sqrt (b - a) * (M + N) := by
  exact (norm_le_component_sum _).trans ((add_le_add
    (norm_continuousOnToLp_le hab f hf.continuousOn hM hfm)
    (norm_continuousOnToLp_le hab g hg hN hgn)).trans_eq (mul_add _ _ _).symm)

end GiantVortex.IntervalH1Analysis
end
