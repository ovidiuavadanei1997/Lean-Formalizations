module

public import GiantVortex.Frozen.IntervalJetValueV1
public import GiantVortex.Frozen.IntervalJetVelocityV1
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Continuity of the literal affine four-coordinate trace on the intrinsic
interval-jet pair. Composing with a continuous family on a compact amplitude
set gives a bounded trace norm. -/

public section
open Set
namespace GiantVortex.IntervalC1

theorem continuous_affine_leftTrace {K T : ℝ} (k : Icc K T) (b bp : ℝ) :
    Continuous (fun z : Jet K T × Jet K T =>
      (![value z.1 k,b+value z.2 k,-velocity z.1 k,-(bp+velocity z.2 k)] : Fin 4 → ℝ)) := by
  have hv : Continuous (fun z : Jet K T => value z k) :=
    (continuous_eval_const k).comp (continuous_fst.comp continuous_subtype_val)
  have hd : Continuous (fun z : Jet K T => velocity z k) :=
    (continuous_eval_const k).comp (continuous_snd.comp continuous_subtype_val)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hv.comp continuous_fst
  · exact continuous_const.add (hv.comp continuous_snd)
  · exact (hd.comp continuous_fst).neg
  · exact (continuous_const.add (hd.comp continuous_snd)).neg

end GiantVortex.IntervalC1
end
