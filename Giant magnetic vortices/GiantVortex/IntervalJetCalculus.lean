module

public import GiantVortex.ContinuousIntervalJet
public import Mathlib.Topology.Order.ProjIcc

/-! Ordinary constructors and derivative representatives for intrinsic interval jets. -/

public section
open Set
namespace GiantVortex.IntervalC1

/-- Construct an intrinsic jet from continuous values and a checked within derivative. -/
@[expose] def ofFunctions {a b : ℝ} (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x) : Jet a b :=
  ⟨(⟨fun x => f x, hf.domRestrict⟩, ⟨fun x => g x, hg.domRestrict⟩),
    ⟨f, fun _ => rfl, fun x => hd x x.property⟩⟩

/-- Clamping supplies an ambient representative without changing any within jet. -/
theorem hasDerivWithinAt_IccExtend_value {a b : ℝ} (hab : a ≤ b)
    (z : Jet a b) (x : Icc a b) :
    HasDerivWithinAt (IccExtend hab (value z)) (velocity z x) (Icc a b) (x : ℝ) := by
  obtain ⟨f, hf, hfd⟩ := exists_representative z
  exact (hfd x).congr_of_mem
    (fun y hy => (IccExtend_of_mem hab (value z) hy).trans (hf ⟨y, hy⟩).symm) x.property

end GiantVortex.IntervalC1
end
