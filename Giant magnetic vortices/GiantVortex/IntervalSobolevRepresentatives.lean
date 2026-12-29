module

public import GiantVortex.IntervalL2Estimates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Representatives for square-integrable weak derivatives on an interval

The inputs are literal L² functions and the distributional test identities.
Representatives and their regularity are conclusions. Neither endpoint values
nor an Euler equation are assumed. This is ordinary analytic infrastructure;
it does not yet define the manuscript's bundled H² carrier or prove its
finite-window estimate.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An L² function with an L² weak derivative has an AC representative on the closed interval. -/
theorem exists_ac_memLp_representative {f g : ℝ → F} {a b : ℝ}
    (hab : a < b) (hf2 : MemLp f 2 (volume.restrict (Icc a b)))
    (hg2 : MemLp g 2 (volume.restrict (Icc a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, φ t • g t) = -(∫ t, deriv φ t • f t)) :
    ∃ u : ℝ → F, AbsolutelyContinuousOnInterval u a b ∧
      f =ᵐ[volume.restrict (Icc a b)] u ∧
      (∀ᵐ t, t ∈ uIcc a b → HasDerivAt u (g t) t) ∧
      MemLp u 2 (volume.restrict (Icc a b)) := by
  obtain ⟨u, hu, hfu, hdu⟩ := exists_absolutelyContinuous_of_weak_derivative hab
    ((show IntegrableOn f (Icc a b) volume from hf2.integrable (by norm_num)).mono_set
      Ioo_subset_Icc_self).locallyIntegrableOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 (hg2.integrable (by norm_num)))
    hweak
  have hfu' : f =ᵐ[volume.restrict (Icc a b)] u := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 hfu
  exact ⟨u, hu, hfu', hdu, hf2.ae_eq hfu'⟩

/-- A continuous version of the a.e. derivative is the actual derivative within the closed interval. -/
theorem hasDerivWithinAt_of_ac_continuous_ae_derivative {f g : ℝ → F} {a b x : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t) (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (g x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hp : HasDerivWithinAt (fun y => f a + ∫ t in a..y, g t) (g x) (Icc a b) x :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)).const_add (f a)
  exact hp.congr_of_mem
    (fun y hy => (sub_eq_iff_eq_add.mp
      (integral_eq_sub_on_subinterval hf (hg.intervalIntegrable_of_Icc (hx.1.trans hx.2))
        hd ⟨le_rfl, hx.1.trans hx.2⟩ hy).symm).trans (add_comm _ _)) hx

/-- Two L² weak derivatives give a continuously differentiable representative on the closed
interval, with an AC first derivative. Endpoint derivatives are derivatives within the interval. -/
theorem exists_c1_representative_of_two_weak_derivatives {f g h : ℝ → F} {a b : ℝ}
    (hab : a < b) (hf2 : MemLp f 2 (volume.restrict (Icc a b)))
    (hg2 : MemLp g 2 (volume.restrict (Icc a b)))
    (hh2 : MemLp h 2 (volume.restrict (Icc a b)))
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, φ t • g t) = -(∫ t, deriv φ t • f t))
    (hgh : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, φ t • h t) = -(∫ t, deriv φ t • g t)) :
    ∃ u v : ℝ → F, AbsolutelyContinuousOnInterval u a b ∧
      AbsolutelyContinuousOnInterval v a b ∧
      f =ᵐ[volume.restrict (Icc a b)] u ∧ g =ᵐ[volume.restrict (Icc a b)] v ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt u (v x) (Icc a b) x) ∧
      (∀ᵐ t, t ∈ uIcc a b → HasDerivAt u (v t) t) ∧
      (∀ᵐ t, t ∈ uIcc a b → HasDerivAt v (h t) t) ∧
      MemLp u 2 (volume.restrict (Icc a b)) ∧ MemLp v 2 (volume.restrict (Icc a b)) := by
  obtain ⟨u, hu, hfu, hdu, hu2⟩ := exists_ac_memLp_representative hab hf2 hg2 hfg
  obtain ⟨v, hv, hgv, hdv, hv2⟩ := exists_ac_memLp_representative hab hg2 hh2 hgh
  have huv : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt u (v t) t :=
    (hdu.and ((ae_restrict_iff' measurableSet_Icc).mp hgv)).mono
      (fun t ht hx => (ht.2 ((uIcc_of_le hab.le) ▸ hx)) ▸ ht.1 hx)
  exact ⟨u, v, hu, hv, hfu, hgv,
    fun x hx => hasDerivWithinAt_of_ac_continuous_ae_derivative hu
      ((uIcc_of_le hab.le) ▸ hv.continuousOn) huv hx, huv, hdv, hu2, hv2⟩

end GiantVortex.IntervalCalculus
end
