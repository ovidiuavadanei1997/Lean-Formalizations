module

public import GiantVortex.Frozen.IntervalH2V1
public import GiantVortex.IntervalH2WeakJets
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
@[expose] public section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- The closed submodule with the literal carrier used by `IntervalH2`. -/
def graphSubmodule (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a b : ℝ) : Submodule ℝ (Jet F a b) :=
  (jetSubmodule F a b).copy
    {z | ∀ (i : Fin 2) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z i.succ t) =
        -(∫ t in Icc a b, deriv φ t • z i.castSucc t)}
    (Set.ext fun z => (mem_jetSubmodule_iff z).symm)

instance instNormedAddCommGroupIntervalH2 : NormedAddCommGroup (IntervalH2 F a b) :=
  inferInstanceAs (NormedAddCommGroup (graphSubmodule F a b))
instance instNormedSpaceIntervalH2 : NormedSpace ℝ (IntervalH2 F a b) :=
  inferInstanceAs (NormedSpace ℝ (graphSubmodule F a b))
instance instCompleteSpaceIntervalH2 : CompleteSpace (IntervalH2 F a b) := by
  change CompleteSpace (graphSubmodule F a b)
  have : IsClosed (graphSubmodule F a b : Set (Jet F a b)) := by
    simpa only [graphSubmodule, Submodule.copy_eq] using
      (isClosed_jetSubmodule (F := F) (a := a) (b := b))
  exact IsClosed.completeSpace_coe

/-- Each L² component is a bounded projection of the full H² space. -/
def component (i : Fin 3) : IntervalH2 F a b →L[ℝ] Lp F 2 (volume.restrict (Icc a b)) :=
  (PiLp.proj 2 _ i).comp (graphSubmodule F a b).subtypeL

@[simp] theorem component_apply (i : Fin 3) (u : IntervalH2 F a b) :
    component i u = u.val i := rfl

/-- The norm is the usual sum-of-squares norm of the three weak derivatives. -/
theorem norm_sq (u : IntervalH2 F a b) : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖component i u‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

theorem norm_component_le (u : IntervalH2 F a b) (i : Fin 3) :
    ‖component i u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val i

omit [CompleteSpace F] in
/-- Restricting an interior-supported test integral to the interval changes nothing. -/
theorem integral_test_eq_setIntegral (f : ℝ → F) {φ : ℝ → ℝ}
    (hs : Function.support φ ⊆ Icc a b) :
    (∫ t, φ t • f t) = ∫ t in Icc a b, φ t • f t := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [Function.notMem_support.mp (fun h => ht (hs h)), zero_smul]

/-- The defining identities also hold as integrals on the whole real line. -/
theorem weak_identity (u : IntervalH2 F a b) (i : Fin 2) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t, φ t • component i.succ u t) = -(∫ t, deriv φ t • component i.castSucc u t) := by
  rw [integral_test_eq_setIntegral _ ((subset_tsupport φ).trans (hs.trans Ioo_subset_Icc_self)),
    integral_test_eq_setIntegral _ (support_deriv_subset.trans (hs.trans Ioo_subset_Icc_self))]
  exact u.property i φ hφ hc hs

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The literal L² energy agrees with the norm of its equivalence class. -/
theorem sqrt_integral_norm_sq (f : Lp F 2 (volume.restrict (Icc a b))) :
    Real.sqrt (∫ t in Icc a b, ‖f t‖ ^ 2) = ‖f‖ := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun t => sq_nonneg ‖f t‖) _)]
  simpa only [one_div] using Real.sqrt_eq_rpow (∫ t in Icc a b, ‖f t‖ ^ 2)

end GiantVortex.IntervalH2Analysis
end
