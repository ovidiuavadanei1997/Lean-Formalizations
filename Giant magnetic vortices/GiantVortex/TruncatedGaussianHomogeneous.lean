module

public import GiantVortex.HalfLineGaussianRestriction
public import GiantVortex.NormalizedGaussianHomogeneous

/-! The homogeneous Weber mode is restricted, never extended by zero. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_truncated_homogeneous {K T c p B : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ContinuousOn dp (Ici K))
    (hbound : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*|d x|) :
    let ha : -1 < K := by linarith only [hK]
    ∃ v : IntervalC1.Jet K T,
      (∀ x : Icc K T, IntervalC1.value v x = d x ∧ IntervalC1.velocity v x = dp x) ∧
      IntervalGaussian.jetNorm ha c p v ≤ (1+B)*(1+K)^(-p) := by
  obtain ⟨z,hz,hn⟩ := exists_halfLine_homogeneous hK hp hB hd hdp hbound hjet
  obtain ⟨v,hv,hvn⟩ := HalfLineGaussian.exists_restricted_jet (T := T) (by linarith only [hK]) z
  exact ⟨v, fun x => ⟨(hv x).1.trans (hz ⟨x,x.property.1⟩).1,
    (hv x).2.trans (hz ⟨x,x.property.1⟩).2⟩, hvn.trans hn⟩

end GiantVortex.NonlinearLeft
end
