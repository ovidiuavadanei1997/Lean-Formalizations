module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Compact variable intervals, represented as the continuous image of one
fixed compact parameter tube. No choice of a uniform radius is needed. -/

public section
open Set
namespace GiantVortex.UniformTaylor

theorem isCompact_variable_interval {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (a r : A → ℝ) (ha : Continuous a) (hr : Continuous r) (hpos : ∀ b, 0 < r b) :
    IsCompact {z : A × ℝ | z.2 ∈ Icc (a z.1-r z.1) (a z.1+r z.1)} := by
  have hc : Continuous (fun z : A × ℝ => (z.1,a z.1+r z.1*z.2)) :=
    continuous_fst.prodMk ((ha.comp continuous_fst).add
      ((hr.comp continuous_fst).mul continuous_snd))
  suffices heq : (fun z : A × ℝ => (z.1,a z.1+r z.1*z.2)) ''
      (univ ×ˢ Icc (-1 : ℝ) 1) = {z : A × ℝ | z.2 ∈ Icc (a z.1-r z.1) (a z.1+r z.1)} by
    rw [← heq]
    exact (isCompact_univ.prod isCompact_Icc).image hc
  ext z
  constructor
  · rintro ⟨⟨b,t⟩,⟨_,ht⟩,rfl⟩
    constructor <;> nlinarith only [hpos b,ht.1,ht.2]
  · intro hz
    refine ⟨(z.1,(z.2-a z.1)/r z.1),⟨mem_univ _,?_,?_⟩,?_⟩
    · exact (le_div_iff₀ (hpos z.1)).mpr (by linarith only [hz.1])
    · exact (div_le_iff₀ (hpos z.1)).mpr (by linarith only [hz.2])
    · apply Prod.ext
      · rfl
      · dsimp only
        field_simp [(hpos z.1).ne']
        linarith

end GiantVortex.UniformTaylor
end
