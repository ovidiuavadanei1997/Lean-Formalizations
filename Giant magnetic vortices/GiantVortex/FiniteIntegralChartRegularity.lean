module

public import GiantVortex.Frozen.IntervalGaussianSourceNormV1
public import GiantVortex.FiniteNonlinearMapSmooth
public import GiantVortex.IntervalWeightedFixedPointRegularity
public import GiantVortex.FiniteNonlinearBallInvariance

/-! C¹ finite-window charts for the literal scalar and magnetic integral equations. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

set_option backward.isDefEq.respectTransparency false in
theorem exists_contDiffOn_finite_integral_fixedPoints {K T c p A β r : ℝ}
    (hKT : K ≤ T) (ha : -1 < K) (hr : 0 < r) (hA : 0 ≤ A)
    (G : C(Icc K T, ℝ)) (v : Jet K T)
    (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) {s : Set ℝ} :
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    let State := WithLp 1 (Jet K T × Jet K T)
    let Eqn := fun C (z : State) =>
      z.fst = C • v + S (scalarSourceMap β G (value z.fst) (value z.snd)) ∧
      z.snd = M (magneticSourceMap G (value z.fst) (value z.snd))
    (∀ F, X (S F) ≤ A * Y F) → (∀ F, X (M F) ≤ A * Y F) →
    (∀ C ∈ s, X (C • v) ≤ r/3) →
    (∀ C ∈ s, ∀ φ h ψ k : Jet K T, X φ+X h ≤ r → X ψ+X k ≤ r →
      X ((C • v+S (scalarSourceMap β G (value φ) (value h)))-
        (C • v+S (scalarSourceMap β G (value ψ) (value k)))) +
      X (M (magneticSourceMap G (value φ) (value h))-
        M (magneticSourceMap G (value ψ) (value k))) ≤
      (1/3:ℝ)*(X (φ-ψ)+X (h-k))) →
    ∃ Z : ℝ → State, ContDiffOn ℝ 1 Z s ∧ ∀ C ∈ s,
      X (Z C).fst + X (Z C).snd ≤ r/2 ∧ Eqn C (Z C) ∧
      ∀ z : State, X z.fst + X z.snd ≤ r → Eqn C z → z = Z C := by
  intro X Y State Eqn hS hM hv hlip
  let P : ℝ × (Jet K T × Jet K T) → Jet K T × Jet K T := fun t =>
    (t.1 • v+S (scalarSourceMap β G (value t.2.1) (value t.2.2)),
      M (magneticSourceMap G (value t.2.1) (value t.2.2)))
  have hPs : ContDiff ℝ 1 P := (contDiff_finite_integral_map hKT
    (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p)
    (fun x => (IntervalGaussian.weight_pos ha c p x).ne')
    (fun x => (IntervalGaussian.derivativeWeight_pos ha c p x).ne') hA G v S M hS hM).of_le
      (by norm_num)
  have hzero : ∀ C ∈ s, X (P (C,0)).1 + X (P (C,0)).2 ≤ r/3 := by
    intro C hC
    simpa only [P,Prod.fst_zero,Prod.snd_zero,
      show value (0:Jet K T)=0 from rfl,scalarSourceMap_zero,magneticSourceMap_zero,
      map_zero,add_zero,show X 0=0 from interval_jetNorm_zero _ _ _ _] using hv C hC
  obtain ⟨Z,hZs,hZ⟩ := exists_contDiffOn_weighted_fixedPoints hKT
    (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p)
    (fun x => (IntervalGaussian.weight_pos ha c p x).ne')
    (fun x => (IntervalGaussian.derivativeWeight_pos ha c p x).ne') P hPs hr hzero
    (fun C hC z u => hlip C hC z.1 z.2 u.1 u.2)
  let e : State ≃L[ℝ] Jet K T × Jet K T := WithLp.prodContinuousLinearEquiv 1 ℝ _ _
  refine ⟨fun C => e.symm (Z C),e.symm.contDiff.comp_contDiffOn hZs,?_⟩
  intro C hC
  refine ⟨(hZ C hC).1,⟨(congrArg Prod.fst (hZ C hC).2.1).symm,
    (congrArg Prod.snd (hZ C hC).2.1).symm⟩,?_⟩
  intro z hn heq
  exact e.injective (((hZ C hC).2.2 (e z) hn (Prod.ext heq.1.symm heq.2.symm)).trans
    (e.apply_symm_apply (Z C)).symm)

end GiantVortex.NonlinearLeft
end
