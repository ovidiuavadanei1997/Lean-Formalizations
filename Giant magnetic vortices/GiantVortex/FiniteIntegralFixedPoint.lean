module

public import GiantVortex.IntervalWeightedBallContraction
public import GiantVortex.Frozen.IntervalGaussianJetNormV1
public import GiantVortex.NonlinearLeftSourceMaps

/-! Banach fixed points of the finite scalar and magnetic response operators. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem existsUnique_finite_integral_fixedPoint {K T c p C r β : ℝ}
    (hKT : K < T) (ha : -1 < K) (hr : 0 ≤ r) (G : C(Icc K T, ℝ))
    (v : Jet K T) (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hball : ∀ φ h : Jet K T,
      IntervalGaussian.jetNorm ha c p φ+IntervalGaussian.jetNorm ha c p h ≤ r →
      IntervalGaussian.jetNorm ha c p (C • v+S (scalarSourceMap β G (value φ) (value h)))+
        IntervalGaussian.jetNorm ha c p (M (magneticSourceMap G (value φ) (value h))) ≤ r)
    (hLip : ∀ φ h ψ k : Jet K T,
      IntervalGaussian.jetNorm ha c p φ+IntervalGaussian.jetNorm ha c p h ≤ r →
      IntervalGaussian.jetNorm ha c p ψ+IntervalGaussian.jetNorm ha c p k ≤ r →
      IntervalGaussian.jetNorm ha c p
        ((C • v+S (scalarSourceMap β G (value φ) (value h)))-
          (C • v+S (scalarSourceMap β G (value ψ) (value k))))+
      IntervalGaussian.jetNorm ha c p
        (M (magneticSourceMap G (value φ) (value h))-
          M (magneticSourceMap G (value ψ) (value k))) ≤
      (1/3:ℝ)*(IntervalGaussian.jetNorm ha c p (φ-ψ)+IntervalGaussian.jetNorm ha c p (h-k))) :
    ∃! z : Jet K T × Jet K T,
      IntervalGaussian.jetNorm ha c p z.1+IntervalGaussian.jetNorm ha c p z.2 ≤ r ∧
      z.1 = C • v+S (scalarSourceMap β G (value z.1) (value z.2)) ∧
      z.2 = M (magneticSourceMap G (value z.1) (value z.2)) := by
  let P : Jet K T × Jet K T → Jet K T × Jet K T := fun z =>
    (C • v+S (scalarSourceMap β G (value z.1) (value z.2)),
      M (magneticSourceMap G (value z.1) (value z.2)))
  obtain ⟨z, hz, huniq⟩ := existsUnique_weighted_ball_fixedPoint hKT.le
    (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p)
    (fun x => (IntervalGaussian.weight_pos ha c p x).ne')
    (fun x => (IntervalGaussian.derivativeWeight_pos ha c p x).ne') hr P
    (fun z => hball z.1 z.2) (fun z u => hLip z.1 z.2 u.1 u.2)
  exact ⟨z, ⟨hz.1, (congrArg Prod.fst hz.2).symm, (congrArg Prod.snd hz.2).symm⟩,
    fun u hu => huniq u ⟨hu.1, Prod.ext hu.2.1.symm hu.2.2.symm⟩⟩

end GiantVortex.NonlinearLeft
end
