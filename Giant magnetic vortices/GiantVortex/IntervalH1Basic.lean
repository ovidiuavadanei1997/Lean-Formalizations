module

public import GiantVortex.Frozen.IntervalH1V1
public import GiantVortex.IntervalH2WeakJets

/-! The full weak H¹ graph is a closed submodule of the two-component L² space. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH1Analysis
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

abbrev Jet (a b : ℝ) := PiLp 2 (fun _ : Fin 2 => Lp F 2 (volume.restrict (Icc a b)))

variable {F} {a b : ℝ}

/-- The weak derivative defect against a fixed test function is bounded linear. -/
def weakDefect (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Jet F a b →L[ℝ] F :=
  (IntervalH2Analysis.pairing φ (hφ.continuous.memLp_of_hasCompactSupport hc)).comp
      (PiLp.proj 2 _ 1) +
    (IntervalH2Analysis.pairing (deriv φ)
      ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv)).comp
      (PiLp.proj 2 _ 0)

def jetSubmodule (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) : Submodule ℝ (Jet F a b) :=
  ⨅ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (_hs : tsupport φ ⊆ Ioo a b), (weakDefect φ hφ hc).ker

theorem mem_jetSubmodule_iff (z : Jet F a b) : z ∈ jetSubmodule F a b ↔
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z 1 t) = -(∫ t in Icc a b, deriv φ t • z 0 t) := by
  simp only [jetSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    weakDefect, add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    IntervalH2Analysis.pairing_apply, add_eq_zero_iff_eq_neg]

theorem isClosed_jetSubmodule : IsClosed (jetSubmodule F a b : Set (Jet F a b)) := by
  simp only [jetSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hc =>
    isClosed_iInter fun _hs => (weakDefect φ hφ hc).isClosed_ker

/-- The exact public carrier, expressed as a closed submodule. -/
def graphSubmodule (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) : Submodule ℝ (Jet F a b) :=
  (jetSubmodule F a b).copy
    {z | ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z 1 t) = -(∫ t in Icc a b, deriv φ t • z 0 t)}
    (Set.ext fun z => (mem_jetSubmodule_iff z).symm)

instance instNormedAddCommGroupIntervalH1 : NormedAddCommGroup (IntervalH1 F a b) :=
  inferInstanceAs (NormedAddCommGroup (graphSubmodule F a b))

instance instNormedSpaceIntervalH1 : NormedSpace ℝ (IntervalH1 F a b) :=
  inferInstanceAs (NormedSpace ℝ (graphSubmodule F a b))

instance instCompleteSpaceIntervalH1 : CompleteSpace (IntervalH1 F a b) := by
  change CompleteSpace (graphSubmodule F a b)
  have : IsClosed (graphSubmodule F a b : Set (Jet F a b)) := by
    simpa only [graphSubmodule, Submodule.copy_eq] using
      (isClosed_jetSubmodule (F := F) (a := a) (b := b))
  exact IsClosed.completeSpace_coe

/-- Projection onto the function class or its weak derivative class. -/
def component (i : Fin 2) : IntervalH1 F a b →L[ℝ] Lp F 2 (volume.restrict (Icc a b)) :=
  (PiLp.proj 2 _ i).comp (graphSubmodule F a b).subtypeL

@[simp] theorem component_apply (i : Fin 2) (u : IntervalH1 F a b) :
    component i u = u.val i := rfl

theorem norm_sq (u : IntervalH1 F a b) : ‖u‖ ^ 2 = ‖component 0 u‖ ^ 2 + ‖component 1 u‖ ^ 2 := by
  calc
    ‖u‖ ^ 2 = ∑ i : Fin 2, ‖component i u‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ u.val
    _ = _ := Fin.sum_univ_two _

theorem norm_component_le (u : IntervalH1 F a b) (i : Fin 2) : ‖component i u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val i

theorem norm_le_component_sum (u : IntervalH1 F a b) :
    ‖u‖ ≤ ‖component 0 u‖ + ‖component 1 u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [norm_sq u, mul_nonneg (norm_nonneg (component 0 u)) (norm_nonneg (component 1 u))]

end GiantVortex.IntervalH1Analysis
end
