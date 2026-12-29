module

public import GiantVortex.HalfLineGaussianRestriction

/-! Unique linear physical restriction to a finite window, with norm bound one. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem existsUnique_restriction {K T c p : ℝ} (ha : -1 < K) (hKT : K < T) :
    ∃! R : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) →ₗ[ℝ] IntervalC1.Jet K T,
      (∀ z x, IntervalC1.value (R z) x = HalfLineC1.value z ⟨x,x.property.1⟩ ∧
        IntervalC1.velocity (R z) x = HalfLineC1.velocity z ⟨x,x.property.1⟩) ∧
      (∀ z, IntervalGaussian.jetNorm ha c p (R z) ≤ ‖z‖) := by
  choose f hf hn using exists_restricted_jet (T := T) ha (c := c) (p := p)
  have hadd : ∀ z u, f (z+u) = f z + f u := fun z u =>
    IntervalC1.ext_value hKT (fun x => (hf (z+u) x).1.trans
      ((congrArg (fun g : C(Ici K,ℝ) => g ⟨x,x.property.1⟩) (HalfLineC1.value_add z u)).trans
        (congrArg₂ (fun a b : ℝ => a+b) (hf z x).1 (hf u x).1).symm))
  have hsmul : ∀ (t : ℝ) z, f (t • z) = t • f z := fun t z =>
    IntervalC1.ext_value hKT (fun x => (hf (t • z) x).1.trans
      ((congrArg (fun g : C(Ici K,ℝ) => g ⟨x,x.property.1⟩) (HalfLineC1.value_smul t z)).trans
        (congrArg (t*·) (hf z x).1).symm))
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, ⟨hf,hn⟩, fun R hR =>
    LinearMap.ext (fun z => IntervalC1.ext_value hKT
      (fun x => (hR.1 z x).1.trans (hf z x).1.symm))⟩

end GiantVortex.HalfLineGaussian
end
