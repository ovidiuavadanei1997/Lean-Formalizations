module

public import GiantVortex.WeberGaussianUniformSlope
public import GiantVortex.WeberFiniteMassState

/-! Actual Gaussian estimates produced from the genuine normalized whole-ray
state, with no solver or derivative estimate added to source hypotheses. -/

public section
open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.WeberGaussianMass
open WeberActualModelKernel

theorem exists_gaussian_normalized_state (ν : Ioi (0 : ℝ)) (c Cq : ℝ) (hc : 0 < c) (hCq : 0 < Cq) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
    ∀ D E : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (Iic (-κ)) (x : ℝ)) →
      Tendsto (fun x : Iic (-κ) => D x /
        (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) →
      ∀ (X : ℝ), κ ≤ X → ∀ q : C(Iic (-X), ℝ),
      (∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2)) →
      ∃ (w : Iic (-X) →ᵇ ℝ) (U : C(Iic (-X), ℝ × ℝ)),
        (∀ x : Iic (-X),
          w x = 1 + ∫ t : ℝ in Iic (x : ℝ), kernel D x t * clamp q t * extendBCF w t) ∧
        (∀ x : Iic (-X),
          (U x).1 = clamp D x * w x ∧
          (U x).2 = clamp E x * w x +
            (∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t) / clamp D x) ∧
        (∀ x : Iic (-X),
          HasDerivWithinAt
            (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
            (U x).2 (Iic (-X)) (x : ℝ) ∧
          HasDerivWithinAt
            (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
            ((((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) + q x) * (U x).1)
            (Iic (-X)) (x : ℝ)) ∧
        Tendsto (fun x : Iic (-X) => (U x).1 / clamp D x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 1) ∧
        (∀ x : Iic (-X), |(U x).1 / clamp D x - 1| ≤
          16 * (∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) *
            exp (16 * ∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|)) ∧
        ‖w‖ ≤ exp (8 * Cq / c) ∧
        (∀ x : Iic (-X), |w x - 1| ≤
          ((8 * Cq / c) * exp (8 * Cq / c)) * exp (-c * (x : ℝ) ^ 2) / |(x : ℝ)| ^ 2) ∧
        ∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
          |(clamp D x ^ 2)⁻¹ *
            ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t| ≤
            ((81 / 25 : ℝ) * Cq * exp (8 * Cq / c) / (c + 1 / 2)) *
              exp (-c * (x : ℝ) ^ 2) / |(x : ℝ)| := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm X hX q hq
  have hκone : 1 ≤ κ := (PrivateWeberModelCutoff.model_cutoff_estimates ν).1
  have hqint := (weighted_gaussian_mass_bound hc hCq (hκone.trans hX) q hq (x := -X) le_rfl).1
  obtain ⟨w, U, hweq, hform, hsol, htail, herr, hnormw⟩ :=
    WeberFiniteMassState.exists_normalized_state ν D E hDE hnorm X hX q hqint
  have hcomp := scalar_model_comparison ν D E hDE hnorm
  have hdne (x : Iic (-X)) : clamp D x ≠ 0 := by
    exact (clamp_pos D (fun y => (hcomp y).2.1) x).ne'
  have hratio (x : Iic (-X)) : (U x).1 / clamp D x = w x := by
    rw [(hform x).1]
    exact mul_div_cancel_left₀ (w x) (hdne x)
  have hwerr : ∀ x : Iic (-X), |w x - 1| ≤ 16 * mass q x * exp (16 * mass q x) := by
    intro x
    have h := herr x
    rw [hratio x] at h
    exact h
  have hnormw' : ‖w‖ ≤ exp (16 * mass q (-X)) := hnormw
  have hbounds := solver_gaussian_bounds hc hCq (hκone.trans hX) q hq w hwerr hnormw'
  refine ⟨w, U, hweq, hform, hsol, htail, herr, hbounds.1, hbounds.2, ?_⟩
  exact eventual_first_slope_gaussian_uniform hc hCq hκone hX D hcomp q hq w hbounds.1

end GiantVortex.WeberGaussianMass
end
