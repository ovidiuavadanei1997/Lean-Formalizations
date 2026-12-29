module

public import GiantVortex.PairedHalfLineC2Basic
import GiantVortex.HalfLineWeightedJetComplete

/-! Completeness of the paired weighted C² graph with its literal sum of
paired suprema. All four derivative constraints are closed. -/

noncomputable section
public section
open Set
namespace GiantVortex.PairedHalfLineC2

theorem isClosed_jetSubmodule (a : ℝ) (wG wH : C(Ici a, ℝ)) :
    IsClosed (jetSubmodule a wG wH : Set (Ambient a)) := by
  simpa only [jetSubmodule, Submodule.coe_inf, Submodule.coe_iInf, Submodule.comap_coe,
    ContinuousLinearMap.coe_coe] using
    (isClosed_iInter (fun j : Fin 2 =>
      (HalfLineC1.isClosed_jetSubmodule a wG wG).preimage (adjacentG a j).continuous)).inter
      (isClosed_iInter (fun j : Fin 2 =>
        (HalfLineC1.isClosed_jetSubmodule a wH wH).preimage (adjacentH a j).continuous))

instance instCompleteSpace {a : ℝ} {wG wH : C(Ici a, ℝ)} :
    CompleteSpace (Jet a wG wH) :=
  (isClosed_jetSubmodule a wG wH).completeSpace_coe

end GiantVortex.PairedHalfLineC2
end
