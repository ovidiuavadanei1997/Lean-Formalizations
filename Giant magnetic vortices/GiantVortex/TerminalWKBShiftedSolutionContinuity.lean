module

public import GiantVortex.TerminalWKBShiftedSolution
public import GiantVortex.TerminalWKBParameterKernel
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Joint position continuity of the literal solution from its continuous BCF correction. -/

public section
open Set Real
open scoped BoundedContinuousFunction
namespace GiantVortex.TerminalWKB

theorem model_joint_continuous {A : Type*} [TopologicalSpace A]
    (p : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, 0 < p a x) (L σ c : ℝ) :
    Continuous (fun z : A × ℝ => FiniteWeber.model (p z.1) L σ c z.2) := by
  exact (continuous_const.mul ((continuous_sqrt.comp hp).inv₀
    (fun z => (sqrt_pos.mpr (hp0 z.1 z.2)).ne'))).mul
      (continuous_exp.comp (continuous_const.mul (action_joint_continuous p hp L)))

theorem shiftedSolution_joint_continuous {A : Type*} [TopologicalSpace A]
    (p : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, 0 < p a x) (L : ℝ)
    (v : A → (Ici L →ᵇ ℝ)) (hv : Continuous v) :
    Continuous (fun z : A × Ici L => shiftedSolution (p z.1) L (v z.1) z.2) := by
  exact (((model_joint_continuous p hp hp0 L (-1) 1).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_eval.comp ((hv.comp continuous_fst).prodMk continuous_snd))).congr
        (fun z => by
          change FiniteWeber.model (p z.1) L (-1) 1 z.2 * v z.1 z.2 = _
          simpa only [projIci_of_mem (a := L) (x := (z.2 : ℝ)) z.2.property] using
            (shiftedSolution_apply (p z.1) (v z.1) z.2.property).symm)

end GiantVortex.TerminalWKB
end
