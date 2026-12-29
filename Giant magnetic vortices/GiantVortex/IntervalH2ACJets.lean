module

public import GiantVortex.IntervalH2Traces

/-! Recovering the full weak-jet identities from absolutely continuous representatives. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- A.e. identification of an AC representative and its L² derivative implies the exact
distributional identity used in the full Sobolev carrier. -/
theorem weak_identity_of_ac (hab : a < b)
    (f g : Lp F 2 (volume.restrict (Icc a b))) {u : ℝ → F}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (heq : f =ᵐ[volume.restrict (Icc a b)] u)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt u (g x) x)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t in Icc a b, φ t • g t) = -(∫ t in Icc a b, deriv φ t • f t) := by
  have h := integral_test_smul_eq_neg_of_absolutelyContinuous hu
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
      ((Lp.memLp g).integrable (by norm_num))) hd hφ hs
  rw [integral_test_eq_setIntegral _ ((subset_tsupport φ).trans (hs.trans Ioo_subset_Icc_self)),
    integral_test_eq_setIntegral _ (support_deriv_subset.trans (hs.trans Ioo_subset_Icc_self))] at h
  rw [h]
  congr 1
  exact integral_congr_ae (heq.symm.mono fun x hx => congrArg (deriv φ x • ·) hx)

end GiantVortex.IntervalH2Analysis
end
