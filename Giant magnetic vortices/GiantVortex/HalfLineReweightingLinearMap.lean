module

public import GiantVortex.HalfLineWeightedJetReweighting

/-! Unique linear inclusion between weighted genuine-jet spaces. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem existsUnique_reweighting {a A : ℝ} {w0 w1 v0 v1 : C(Ici a, ℝ)}
    (hw0 : ∀ x, 0 < w0 x) (hw1 : ∀ x, 0 < w1 x)
    (hv0 : ∀ x, 0 < v0 x) (hv1 : ∀ x, 0 < v1 x) (hA : 0 ≤ A)
    (h0 : ∀ x, w0 x ≤ A*v0 x) (h1 : ∀ x, w1 x ≤ A*v1 x) :
    ∃! I : Jet a w0 w1 →ₗ[ℝ] Jet a v0 v1,
      (∀ z x, value (I z) x = value z x ∧ velocity (I z) x = velocity z x) ∧
      (∀ z, ‖I z‖ ≤ A*‖z‖) := by
  choose f hf hn using exists_reweighted_jet hw0 hw1 hv0 hv1 hA h0 h1
  have hadd : ∀ z u, f (z+u) = f z + f u := fun z u =>
    ext_value (fun x => (hv0 x).ne') (fun x => (hv1 x).ne') (fun x => by
      simpa only [value_add, ContinuousMap.add_apply, (hf z x).1, (hf u x).1] using (hf (z+u) x).1)
  have hsmul : ∀ (t : ℝ) z, f (t • z) = t • f z := fun t z =>
    ext_value (fun x => (hv0 x).ne') (fun x => (hv1 x).ne') (fun x => by
      simpa only [value_smul, ContinuousMap.smul_apply, (hf z x).1] using (hf (t • z) x).1)
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, ⟨hf, hn⟩, fun I hI =>
    LinearMap.ext (fun z => ext_value (fun x => (hv0 x).ne') (fun x => (hv1 x).ne')
      (fun x => (hI.1 z x).1.trans (hf z x).1.symm))⟩

end GiantVortex.HalfLineC1
end
