module

public import GiantVortex.IntervalH2Traces

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Interior smooth tests distinguish L² classes on a finite closed interval. -/
theorem lp_eq_of_test_integrals_eq (f g : Lp F 2 (volume.restrict (Icc a b)))
    (h : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • f t) = ∫ t in Icc a b, φ t • g t) : f = g := by
  have hf : LocallyIntegrableOn (fun t => f t) (Ioo a b) :=
    ((show IntegrableOn (fun t => f t) (Icc a b) volume from
      (Lp.memLp f).integrable (by norm_num)).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  have hg : LocallyIntegrableOn (fun t => g t) (Ioo a b) :=
    ((show IntegrableOn (fun t => g t) (Icc a b) volume from
      (Lp.memLp g).integrable (by norm_num)).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  have hz : ∀ᵐ t, t ∈ Ioo a b → f t - g t = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg) (by
      intro φ hφ hc hs
      simp only [smul_sub]
      rw [integral_sub (integrable_test_smul_of_locallyIntegrableOn hf hφ.continuous hc hs)
        (integrable_test_smul_of_locallyIntegrableOn hg hφ.continuous hc hs),
        integral_test_eq_setIntegral _ ((subset_tsupport φ).trans (hs.trans Ioo_subset_Icc_self)),
        integral_test_eq_setIntegral _ ((subset_tsupport φ).trans (hs.trans Ioo_subset_Icc_self)),
        h φ hφ hc hs, sub_self])
  apply Lp.ext
  have hae : f =ᵐ[volume.restrict (Ioo a b)] g :=
    (ae_restrict_iff' measurableSet_Ioo).2 (hz.mono fun t ht hx => sub_eq_zero.mp (ht hx))
  exact hae.filter_mono (by rw [restrict_Ioo_eq_restrict_Icc])

/-- The zeroth L² component determines the two weak derivatives uniquely. -/
theorem component_zero_injective : Function.Injective (component (F := F) (a := a) (b := b) 0) := by
  intro u v h0
  have step (i : Fin 2) (hi : component i.castSucc u = component i.castSucc v) :
      component i.succ u = component i.succ v := by
    apply lp_eq_of_test_integrals_eq
    intro φ hφ hc hs
    change (∫ t in Icc a b, φ t • u.val i.succ t) = ∫ t in Icc a b, φ t • v.val i.succ t
    rw [u.property i φ hφ hc hs, v.property i φ hφ hc hs]
    change -(∫ t in Icc a b, deriv φ t • component i.castSucc u t) =
      -(∫ t in Icc a b, deriv φ t • component i.castSucc v t)
    rw [hi]
  have h1 := step 0 h0
  have h2 := step 1 h1
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The continuous value map faithfully embeds the full Sobolev space. -/
theorem representative_zero_injective (hab : a < b) :
    Function.Injective (representative (F := F) hab 0) := by
  intro u v h
  apply component_zero_injective
  apply Lp.ext
  filter_upwards [represents_representative hab 0 u, represents_representative hab 0 v,
    ae_restrict_mem measurableSet_Icc] with x hu hv hx
  exact (hu hx).trans ((congrArg (fun f : C(Icc a b, F) => f ⟨x, hx⟩) h).trans (hv hx).symm)

/-- The C¹ jet in the product sup norm; the derivative compatibility is proved in `hasDerivWithinAt_representative`. -/
def c1JetCLM (hab : a < b) : IntervalH2 F a b →L[ℝ] C(Icc a b, F) × C(Icc a b, F) :=
  (representativeCLM hab 0).prod (representativeCLM hab 1)

theorem c1JetCLM_injective (hab : a < b) : Function.Injective (c1JetCLM (F := F) hab) := by
  intro u v h
  exact representative_zero_injective hab (congrArg Prod.fst h)

theorem norm_c1JetCLM_apply_le (hab : a < b) (u : IntervalH2 F a b) :
    ‖c1JetCLM hab u‖ ≤ traceConstant a b * ‖u‖ := by
  apply max_le
  · exact (ContinuousMap.norm_le _ (mul_nonneg (traceConstant_nonneg hab) (norm_nonneg u))).mpr
      (norm_representative_apply_le hab 0 u)
  · exact (ContinuousMap.norm_le _ (mul_nonneg (traceConstant_nonneg hab) (norm_nonneg u))).mpr
      (norm_representative_apply_le hab 1 u)

end GiantVortex.IntervalH2Analysis
end
