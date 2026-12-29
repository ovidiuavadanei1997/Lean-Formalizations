module

public import GiantVortex.InterfaceWKBPositionForcingTraces
public import GiantVortex.InterfaceWKBReflectionJets
public import GiantVortex.RightRayScalarVelocityZeroLimit
public import GiantVortex.RightRayRecessiveClassification
public import GiantVortex.LeftlineActualPhiTracePreludeV1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual inward interface profile spans the positive normalized WKB
branch. All four state traces are proved from the actual equations. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem actual_scalar_eq_amplitude_mul (β : Ioo (0 : ℝ) 4) {L : ℝ} (hL : 2 ≤ L)
    (d : ℝ → ℝ) (hd : ContDiffOn ℝ 2 d (Ici L)) (hdpos : ∀ η ∈ Ici L, 0 < d η)
    (hdode : ∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
      ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) + (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η)
    (hdnorm : Tendsto (fun η => d η / FiniteWeber.model
      (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1 η) atTop (𝓝 1)) :
    0 < (interfaceOrbit β).1 (-L) / d L ∧
      ∀ η ∈ Ici L,
        (interfaceOrbit β).1 (-η) = ((interfaceOrbit β).1 (-L) / d L) * d η ∧
        -deriv (interfaceOrbit β).1 (-η) =
          ((interfaceOrbit β).1 (-L) / d L) * derivWithin d (Ici L) η := by
  have hU : InterfaceSolution β (interfaceOrbit β) := ((interfaceOrbit_characterization β).1 _).mpr rfl
  let u := fun η => (interfaceOrbit β).1 (-η)
  let Q := fun η => (interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
    (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2
  have huc : ContDiffOn ℝ 2 u (Ici L) := (hU.1.comp contDiff_neg).contDiffOn
  have hQc : ContinuousOn Q (Ici L) :=
    ((((hU.2.1.continuous.comp continuous_neg).pow 2).sub continuous_const).add
      (continuous_const.mul ((hU.1.continuous.comp continuous_neg).pow 2))).continuousOn
  have huode : ∀ η ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) η = Q η * u η :=
    fun η hη => (reflected_second_jet hU.1 (uniqueDiffOn_Ici L) hη).trans
      ((hU.2.2.1 (-η)).trans (by dsimp only [Q, u]; ring))
  have hdj := fun η hη => (hd.differentiableOn (by norm_num) η hη).hasDerivWithinAt
  have hdpj := fun η hη => ((hd.derivWithin (uniqueDiffOn_Ici L) (by norm_num) :
    ContDiffOn ℝ 1 (derivWithin d (Ici L)) (Ici L)).differentiableOn_one η hη).hasDerivWithinAt.congr_deriv
      (hdode η hη)
  have hz := normalized_position_and_forcing_tendsto_zero β hL d hdnorm
  have hdpzero := RightRayScalarVelocityZeroLimit.velocity_tendsto_zero_of_position_and_forcing
    d (derivWithin d (Ici L)) (fun η => Q η * d η) hdj hdpj (hQc.mul hd.continuousOn) hz.1 hz.2
  have hupzero : Tendsto (derivWithin u (Ici L)) atTop (𝓝 0) := by
    refine (show Tendsto (fun η => -deriv (interfaceOrbit β).1 (-η)) atTop (𝓝 0) by
      simpa only [Function.comp_def, neg_zero] using
        ((LeftlineActualPhiAmplitudeV1.actual_scalar_velocity_tendsto_zero β).comp
          tendsto_neg_atTop_atBot).neg).congr' ((eventually_ge_atTop L).mono (fun η hη => ?_))
    exact (reflected_first_jet hU.1 (uniqueDiffOn_Ici L η hη)).symm
  have hscale := RightRayRecessiveClassification.scale_eq_on_Ici_of_zero_state_traces
    Q u (derivWithin u (Ici L)) d (derivWithin d (Ici L))
    (fun η hη => (huc.differentiableOn (by norm_num) η hη).hasDerivWithinAt)
    (fun η hη => ((huc.derivWithin (uniqueDiffOn_Ici L) (by norm_num) :
      ContDiffOn ℝ 1 (derivWithin u (Ici L)) (Ici L)).differentiableOn_one η hη).hasDerivWithinAt.congr_deriv
        (huode η hη)) hdj hdpj hdpos
    (hU.2.2.2.2.1.comp tendsto_neg_atTop_atBot) hupzero hz.1 hdpzero
  exact ⟨div_pos ((interfaceOrbit_characterization β).2.1 (-L)).1 (hdpos L le_rfl),
    fun η hη => ⟨(hscale η hη).1,
      (reflected_first_jet hU.1 (uniqueDiffOn_Ici L η hη)).symm.trans (hscale η hη).2⟩⟩

end GiantVortex.InterfaceWKB
end
