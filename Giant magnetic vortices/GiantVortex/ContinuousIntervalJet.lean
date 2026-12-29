module

public import GiantVortex.Frozen.IntervalContinuousPairV1
public import GiantVortex.Frozen.IntervalJetSubmoduleV1
public import GiantVortex.Frozen.IntervalJetCarrierV1
public import GiantVortex.Frozen.IntervalJetValueV1
public import GiantVortex.Frozen.IntervalJetVelocityV1
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Basic access and extensionality for intrinsic interval jets. -/

public section
open Set
namespace GiantVortex.IntervalC1

/-- Every intrinsic jet has an ambient representative for its within derivatives. -/
theorem exists_representative {a b : ℝ} (z : Jet a b) :
    ∃ f : ℝ → ℝ, (∀ x : Icc a b, f x = value z x) ∧
      ∀ x : Icc a b, HasDerivWithinAt f (velocity z x) (Icc a b) (x : ℝ) :=
  z.property

/-- On a nondegenerate interval the continuous derivative is intrinsic. -/
theorem ext_value {a b : ℝ} (hab : a < b) {z w : Jet a b}
    (h : ∀ x, value z x = value w x) : z = w := by
  obtain ⟨f, hf, hfd⟩ := exists_representative z
  obtain ⟨g, hg, hgd⟩ := exists_representative w
  have hfg : ∀ t ∈ Icc a b, f t = g t := by
    intro t ht
    exact (hf ⟨t, ht⟩).trans ((h ⟨t, ht⟩).trans (hg ⟨t, ht⟩).symm)
  have hv : ∀ x, velocity z x = velocity w x := by
    intro x
    exact ((hfd x).derivWithin (uniqueDiffOn_Icc hab x x.property)).symm.trans
      (((hgd x).congr_of_mem hfg x.property).derivWithin
        (uniqueDiffOn_Icc hab x x.property))
  exact Subtype.ext (Prod.ext (ContinuousMap.ext h) (ContinuousMap.ext hv))

end GiantVortex.IntervalC1
end
