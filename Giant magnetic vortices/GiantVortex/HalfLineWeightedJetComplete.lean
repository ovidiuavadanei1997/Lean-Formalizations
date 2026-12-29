module

public import GiantVortex.HalfLineIntegralCharacterization
public import GiantVortex.HalfLineWeightedIntegral

/-! Completeness of the genuine weighted C¹ graph on the whole half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem isClosed_jetSubmodule (a : ℝ) (w0 w1 : C(Ici a, ℝ)) :
    IsClosed (jetSubmodule a w0 w1 : Set (Pair a)) := by
  have hset : (jetSubmodule a w0 w1 : Set (Pair a)) =
      ⋂ x : Ici a, {z : Pair a | w0 x * z.fst x = w0 ⟨a, le_rfl⟩ * z.fst ⟨a, le_rfl⟩ +
        ∫ t in a..(x : ℝ), extend (w1 * z.snd.toContinuousMap) t} :=
    Set.ext (fun z => by
      change (z ∈ jetSubmodule a w0 w1) ↔ _
      simpa only [mem_iInter, mem_ofPred_eq] using
        mem_iff_integral w0 w1 z)
  rw [hset]
  exact isClosed_iInter (fun x => isClosed_eq
    (continuous_const.mul ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (WithLp.continuous_fst 1 _ _)))
    ((continuous_const.mul ((BoundedContinuousFunction.evalCLM ℝ (⟨a, le_rfl⟩ : Ici a)).continuous.comp
      (WithLp.continuous_fst 1 _ _))).add
      ((continuous_integral_weighted (b := (x : ℝ)) w1).comp (WithLp.continuous_snd 1 _ _))))

instance instCompleteSpace {a : ℝ} {w0 w1 : C(Ici a, ℝ)} :
    CompleteSpace (Jet a w0 w1) :=
  (isClosed_jetSubmodule a w0 w1).completeSpace_coe

/-- The two-profile source ball uses all four normalized suprema. -/
theorem pair_norm_eq {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))) :
    ‖z‖ = (‖z.fst.val.fst‖ + ‖z.fst.val.snd‖) +
      (‖z.snd.val.fst‖ + ‖z.snd.val.snd‖) := by
  exact (WithLp.prod_norm_eq_of_L1 z).trans
    (congrArg₂ (fun u v : ℝ => u + v) (norm_eq z.fst) (norm_eq z.snd))

end GiantVortex.HalfLineC1
end
