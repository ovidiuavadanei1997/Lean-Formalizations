module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.ContinuousMap.Basic
import GiantVortex.Frozen.WeberModelWellDefinedV1
import GiantVortex.PrivateWeberModelAsymptotics
import GiantVortex.PrivateWeberRawUniqueness
import Mathlib.Tactic.Linarith

/-! Ambient representatives of the already characterized raw Weber state.
The exact negative-ray equation, positivity, quantitative slope and decay
are produced; no model asymptotic is an additional premise. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem exists_ambient_weber_tail (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    0 < κ ∧ ∃ F G : ℝ → ℝ, Continuous F ∧ Continuous G ∧
      Tendsto F atBot (𝓝 0) ∧
      (∀ x ∈ Iio (-κ), HasDerivAt F (G x) x ∧
        HasDerivAt G ((x ^ 2 / 4 - (ν : ℝ) / 2) * F x) x) ∧
      (∀ x ∈ Iic (-κ), 0 < F x ∧
        |G x / F x - (a / x - x / 2)| ≤ 18 * |a * (a - 1)| / (5 * |x| ^ 3)) := by
  intro a κ
  obtain ⟨⟨U, hU, _hunique⟩, _hpositive⟩ := weber_model_well_defined ν
  have hκ : 0 < κ := (PrivateWeberModelCutoff.model_cutoff_estimates ν).2.1
  let ret : ℝ → Iic (-κ) := fun t => ⟨min t (-κ), min_le_right _ _⟩
  let F : ℝ → ℝ := fun t => (U (ret t)).1
  let G : ℝ → ℝ := fun t => (U (ret t)).2
  have hret : Continuous ret :=
    (continuous_id.min continuous_const).subtype_mk (fun t => min_le_right t (-κ))
  have hFc : Continuous F := (U.continuous.comp hret).fst
  have hGc : Continuous G := (U.continuous.comp hret).snd
  have hq := PrivateWeberModelAsymptotics.model_weber_raw_estimates ν U hU
  have hnorm : Tendsto
      (fun x : Iic (-κ) => (U x).1 / PrivateWeberModelKernel.weight ν (x : ℝ))
      (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    convert hU.2 using 1
    funext x
    rw [PrivateWeberStateBounds.weight_eq_goal_normalizer (ν : ℝ)
      (by have hx : (x : ℝ) ≤ -κ := x.property; linarith only [hx, hκ])]
  have hamb := PrivateWeberRawUniqueness.normalization_to_ambient
    (fun x : Iic (-κ) => (U x).1) (PrivateWeberModelKernel.weight ν) hnorm
  have hweight : ∀ᶠ x : ℝ in atBot, PrivateWeberModelKernel.weight ν x ≠ 0 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (PrivateWeberModelKernel.weight_pos ν hx).ne'
  have hlim : Tendsto F atBot (𝓝 0) :=
    PrivateScalarRecessiveClassification.tendsto_zero_of_ratio_limit F
      (PrivateWeberModelKernel.weight ν) hweight
      (PrivateWeberRawUniqueness.weight_tendsto_zero ν) hamb
  refine ⟨hκ, F, G, hFc, hGc, hlim, ?_, ?_⟩
  · intro x hx
    have hj := hU.1 ⟨x, hx.le⟩
    have hFj := hj.1.hasDerivAt (Iic_mem_nhds hx)
    have hGj := hj.2.hasDerivAt (Iic_mem_nhds hx)
    simpa only [F, G, ret, min_eq_left hx.le] using And.intro hFj hGj
  · intro x hx
    have hh := hq ⟨x, hx⟩
    simpa only [F, G, ret, min_eq_left hx] using And.intro hh.2.1 hh.2.2.2

end GiantVortex
end
