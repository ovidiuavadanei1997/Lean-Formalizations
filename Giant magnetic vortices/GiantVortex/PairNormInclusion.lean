module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! A norm-nonincreasing linear inclusion lifts to the exact product sum norm. -/

noncomputable section
public section
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in
theorem exists_sum_pair_inclusion {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : E →L[ℝ] F) (hn : ∀ z, ‖I z‖ ≤ ‖z‖) :
    ∃ J : WithLp 1 (E × E) →L[ℝ] WithLp 1 (F × F),
      (∀ z, (J z).fst = I z.fst ∧ (J z).snd = I z.snd) ∧
      (∀ z, ‖J z‖ ≤ ‖z‖) := by
  let e := WithLp.prodContinuousLinearEquiv 1 ℝ E E
  let f := WithLp.prodContinuousLinearEquiv 1 ℝ F F
  let J := f.symm.toContinuousLinearMap.comp ((I.prodMap I).comp e.toContinuousLinearMap)
  refine ⟨J,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro z
  rw [WithLp.prod_norm_eq_of_L1,WithLp.prod_norm_eq_of_L1]
  exact add_le_add (hn z.fst) (hn z.snd)

end GiantVortex
end
