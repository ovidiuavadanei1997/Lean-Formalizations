module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! Genuine first jets restricted from a closed interval to a smaller one. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem derivWithin_restrict_Icc {L M T : ℝ} {f : ℝ → ℝ}
    (hLM : L < M) (hMT : M ≤ T) (hf : ContDiffOn ℝ 1 f (Icc L T))
    {x : ℝ} (hx : x ∈ Icc L M) :
    derivWithin f (Icc L M) x = derivWithin f (Icc L T) x := by
  have hsub : Icc L M ⊆ Icc L T := Icc_subset_Icc le_rfl hMT
  exact ((hf.differentiableOn (by norm_num) x (hsub hx)).hasDerivWithinAt.mono hsub).derivWithin
    (uniqueDiffOn_Icc hLM x hx)

end GiantVortex.CoreWKB
end
