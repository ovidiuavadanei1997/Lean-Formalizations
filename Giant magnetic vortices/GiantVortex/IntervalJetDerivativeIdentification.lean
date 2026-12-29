module

public import GiantVortex.IntervalJetCalculus

/-! Identification of intrinsic interval velocities from value representatives. -/

public section
open Set
namespace GiantVortex.IntervalC1

theorem velocity_eq_of_value {K T : ℝ} (hKT : K < T) (z : Jet K T) {f fp : ℝ → ℝ}
    (hf : ∀ x : Icc K T, value z x = f x)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt f (fp x) (Icc K T) x) :
    ∀ x : Icc K T, velocity z x = fp x := by
  intro x
  have h := (hasDerivWithinAt_IccExtend_value hKT.le z x).congr_of_mem
    (fun t ht => (hf ⟨t,ht⟩).symm.trans (IccExtend_of_mem hKT.le (value z) ht).symm) x.property
  exact (h.derivWithin (uniqueDiffOn_Icc hKT x x.property)).symm.trans
    ((hd x x.property).derivWithin (uniqueDiffOn_Icc hKT x x.property))

end GiantVortex.IntervalC1
end
