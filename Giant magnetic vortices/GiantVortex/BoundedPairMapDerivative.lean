module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Differentiation through two bounded response maps and a fixed coordinate equivalence. -/

public section
namespace GiantVortex.NonlinearLeft

theorem bounded_pair_map_hasFDerivAt {X E F T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (e : (E × E) ≃L[ℝ] T) (S M : F →L[ℝ] E)
    (Ns Nm : X → F) (Ls Lm : X →L[ℝ] F) (z : X)
    (hs : HasFDerivAt Ns Ls z) (hm : HasFDerivAt Nm Lm z) :
    HasFDerivAt (fun v => e (S (Ns v),M (Nm v)))
      (e.toContinuousLinearMap.comp ((S.comp Ls).prod (M.comp Lm))) z :=
  e.toContinuousLinearMap.hasFDerivAt.comp z
    ((S.hasFDerivAt.comp z hs).prodMk (M.hasFDerivAt.comp z hm))

end GiantVortex.NonlinearLeft
end
