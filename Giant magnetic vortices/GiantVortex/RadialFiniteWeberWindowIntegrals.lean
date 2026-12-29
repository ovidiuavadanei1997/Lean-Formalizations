module

public import GiantVortex.RadialFiniteWeberInverseIntegral
public import GiantVortex.RadialFiniteWeberWeightedMajorant
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! The overlap three-term integral is proved first and then consumed for the error norm. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem symbol_window_integrals {L T β D : ℝ} {Φ p : ℝ → ℝ}
    (hL : 0 < L) (hLT : L < T) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hΦ : ContDiffOn ℝ 2 Φ (Icc L T)) (hp : ContDiffOn ℝ 2 p (Icc L T))
    (hppos : ∀ η ∈ Icc L T, 0 < p η)
    (hbound : ∀ η ∈ Icc L T,
      β * (Φ η) ^ 2 / p η + (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 3 +
        |derivWithin (derivWithin p (Icc L T)) (Icc L T) η| / (p η) ^ 2 ≤ D / η ^ 3) :
    (∫ η in L..T,
      β * (Φ η) ^ 2 / p η + (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 3 +
        |derivWithin (derivWithin p (Icc L T)) (Icc L T) η| / (p η) ^ 2) ≤ D / (2 * L ^ 2) ∧
    (∫ η in L..T,
      |β * (Φ η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc L T)) (Icc L T) η / p η| / p η)
          ≤ D / (2 * L ^ 2) := by
  have hs : UniqueDiffOn ℝ (Icc L T) := uniqueDiffOn_Icc hLT
  have hp₁ : ContDiffOn ℝ 1 (derivWithin p (Icc L T)) (Icc L T) := hp.derivWithin hs (by norm_num)
  have hp₂ : ContDiffOn ℝ 0 (derivWithin (derivWithin p (Icc L T)) (Icc L T)) (Icc L T) := hp₁.derivWithin hs (by norm_num)
  have hnz : ∀ η ∈ Icc L T, p η ≠ 0 := fun η hη => (hppos η hη).ne'
  have hp₂nz : ∀ η ∈ Icc L T, (p η) ^ 2 ≠ 0 := fun η hη => pow_ne_zero 2 (hnz η hη)
  have hp₃nz : ∀ η ∈ Icc L T, (p η) ^ 3 ≠ 0 := fun η hη => pow_ne_zero 3 (hnz η hη)
  have hM : ContinuousOn (fun η => β * (Φ η) ^ 2 / p η + (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 3 + |derivWithin (derivWithin p (Icc L T)) (Icc L T) η| / (p η) ^ 2) (Icc L T) := (((continuousOn_const.mul (hΦ.continuousOn.pow 2)).div hp.continuousOn hnz).add ((hp₁.continuousOn.pow 2).div (hp.continuousOn.pow 3) hp₃nz)).add (hp₂.continuousOn.abs.div (hp.continuousOn.pow 2) hp₂nz)
  have hmass := integral_le_inverse_cube hL hLT.le hD hM hbound
  have hE : ContinuousOn (fun η => |β * (Φ η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 2 + (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc L T)) (Icc L T) η / p η| / p η) (Icc L T) := (((continuousOn_const.mul (hΦ.continuousOn.pow 2)).sub ((continuousOn_const.mul (hp₁.continuousOn.pow 2)).div (hp.continuousOn.pow 2) hp₂nz)).add ((continuousOn_const.mul hp₂.continuousOn).div hp.continuousOn hnz)).abs.div hp.continuousOn hnz
  have hemono := intervalIntegral.integral_mono_on (μ := volume) hLT.le (hE.intervalIntegrable_of_Icc hLT.le) (hM.intervalIntegrable_of_Icc hLT.le) (fun η hη => error_le_three_terms (hppos η hη) hβ)
  exact ⟨hmass, hemono.trans hmass⟩

end GiantVortex.RadialFiniteWeber
end
