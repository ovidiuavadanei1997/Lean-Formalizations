module

public import GiantVortex.InterfaceWindowEstimate
public import GiantVortex.InterfaceWindowNorms

/-! Exact physical provider for the complete public finite-window estimate. -/

noncomputable section
public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

/-- The printed compactness/contradiction argument with every physical input supplied. -/
theorem interface_finite_window_estimate_v1 :
    let leftData : Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
          (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J →
      ∃ K₀ : ℝ, ∃ hK₀ : 0 < K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
        ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-K) K,
          let hab : -K < K := (neg_lt_zero.mpr (hK₀.trans_le hK)).trans (hK₀.trans_le hK)
          let v : Fin 2 → C(Icc (-K) K, EuclideanSpace ℝ (Fin 2)) := fun i =>
            (intervalH2_existsUnique_representative hab V i).exists.choose
          let Cminus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
            v 0 ⟨-K, le_rfl, hab.le⟩ 0, v 0 ⟨-K, le_rfl, hab.le⟩ 1,
            v 1 ⟨-K, le_rfl, hab.le⟩ 0, v 1 ⟨-K, le_rfl, hab.le⟩ 1]
          let Cplus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
            v 0 ⟨K, hab.le, le_rfl⟩ 0, v 0 ⟨K, hab.le, le_rfl⟩ 1,
            v 1 ⟨K, hab.le, le_rfl⟩ 0, v 1 ⟨K, hab.le, le_rfl⟩ 1]
          ‖V.val‖ ≤ C * (
            Real.sqrt (∫ y in Icc (-K) K,
              ‖V.val 2 y - interfaceJacobiPotential β y (V.val 0 y)‖ ^ 2) +
            Metric.infDist Cminus ((WithLp.toLp 2) '' leftData β K) +
            Metric.infDist Cplus ((WithLp.toLp 2) '' interfaceRightData β K)) := by
  dsimp only
  intro J hJ
  obtain ⟨K₀, hK₀, hestimate⟩ := InterfaceWindow.exists_uniform_physical_estimate J hJ
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hestimate K hK
  refine ⟨C, hC, fun β hβ V => ?_⟩
  let hab : -K < K := (neg_lt_zero.mpr (hK₀.trans_le hK)).trans (hK₀.trans_le hK)
  have hrep0 := InterfaceWindow.frozen_representative_eq hab V 0
  have hrep1 := InterfaceWindow.frozen_representative_eq hab V 1
  simpa only [InterfaceWindow.norm_eq_ambient,
    ← InterfaceWindow.sqrt_integral_literal_residual,
    hrep0, hrep1, IntervalH2Analysis.euclideanTrace_apply,
    InterfaceWindow.euclideanLeft, InterfaceWindow.euclideanRight, InterfaceWindow.leftData]
    using hbound β hβ V

end GiantVortex.Internal
end
