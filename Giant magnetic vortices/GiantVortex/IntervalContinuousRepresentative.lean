module

public import GiantVortex.IntervalSobolevRepresentatives
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Unique continuous representatives on the closed interval

Representatives are continuous maps on the interval itself. Their endpoint
values are fixed by the a.e. class; no value is chosen on an excluded boundary.
-/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- A continuous map represents an ambient function almost everywhere on the interval. -/
def Represents (f : ℝ → F) (u : C(Icc a b, F)) : Prop :=
  ∀ᵐ x ∂volume.restrict (Icc a b), ∀ hx : x ∈ Icc a b, f x = u ⟨x, hx⟩

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Continuous representatives are unique, including their endpoint values. -/
theorem Represents.unique {f : ℝ → F} {u v : C(Icc a b, F)} (hab : a < b)
    (hu : Represents f u) (hv : Represents f v) : u = v := by
  have heq : (fun x => u (projIcc a b hab.le x)) =ᵐ[volume.restrict (Icc a b)]
      (fun x => v (projIcc a b hab.le x)) :=
    ((hu.and hv).and (ae_restrict_mem measurableSet_Icc)).mono fun x hx => by
      simpa only [projIcc_of_mem hab.le hx.2] using (hx.1.1 hx.2).symm.trans (hx.1.2 hx.2)
  exact ContinuousMap.ext fun x => by
    simpa only [projIcc_of_mem hab.le x.2] using
      Measure.eqOn_Icc_of_ae_eq volume hab.ne heq
        (u.continuous.comp continuous_projIcc).continuousOn
        (v.continuous.comp continuous_projIcc).continuousOn x.2

/-- L² weak differentiability supplies exactly one continuous representative on the interval. -/
theorem existsUnique_represents_of_weak_derivative {f g : ℝ → F} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, φ t • g t) = -(∫ t, deriv φ t • f t)) :
    ∃! u : C(Icc a b, F), Represents f u := by
  obtain ⟨u, hu, hfu, _hdu, _hu2⟩ := exists_ac_memLp_representative hab hf hg hweak
  let U : C(Icc a b, F) := ⟨fun x => u x, ((uIcc_of_le hab.le) ▸ hu.continuousOn).domRestrict⟩
  have hU : Represents f U := hfu.mono fun x hx _ => hx
  exact ⟨U, hU, fun v hv => hv.unique hab hU⟩

end GiantVortex.IntervalCalculus
end
