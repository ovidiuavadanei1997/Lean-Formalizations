module

public import GiantVortex.PrivateWeberModelKernel
public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.PrivateScalarRecessiveClassification
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary representation bridges for unrestricted raw-state uniqueness.
The Gaussian limit is supplied by the existing canonical density theorem.
The scalar classification dependency is still unelaborated. -/

public section

open Set Real Filter
open scoped Topology

namespace GiantVortex.PrivateWeberRawUniqueness

open PrivateWeberModelKernel PrivateScalarRecessiveClassification

/-- Existing arbitrary-real-power Gaussian decay applies to the literal
weight; no polynomial estimate or decay premise is added. -/
theorem weight_tendsto_zero (ν : ℝ) :
    Tendsto (weight ν) atBot (𝓝 (0 : ℝ)) := by
  have heq : weight ν = fun t : ℝ =>
      PrivateGaussianMoments.density ((ν - 1) / 2) (1 / 4) (-t) := by
    funext t
    dsimp only [weight, PrivateGaussianMoments.density]
    rw [show -(t ^ 2) / 4 = -(1 / 4 : ℝ) * (-t) ^ 2 by ring]
  rw [heq]
  exact (PrivateGaussianMoments.density_tendsto_zero ((ν - 1) / 2)
    (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_neg_atBot_atTop

/-- The literal min retraction tends to the exact source pullback filter. -/
theorem min_retraction_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ => (⟨min t c, min_le_right t c⟩ : Iic c)) atBot
      (comap (fun x : Iic c => (x : ℝ)) atBot) := by
  apply tendsto_comap_iff.mpr
  exact tendsto_atBot_mono (fun t : ℝ => min_le_left t c) tendsto_id

/-- Pullback normalization gives ambient normalization of the min test.
The denominator is evaluated at the original real input eventually. -/
theorem normalization_to_ambient {c A : ℝ} (u : Iic c → ℝ) (D : ℝ → ℝ)
    (hu : Tendsto (fun x : Iic c => u x / D (x : ℝ))
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 A)) :
    Tendsto (fun t : ℝ => u ⟨min t c, min_le_right t c⟩ / D t)
      atBot (𝓝 A) := by
  have h := hu.comp (min_retraction_tendsto c)
  apply h.congr'
  filter_upwards [eventually_le_atBot c] with t ht
  change u ⟨min t c, min_le_right t c⟩ / D (min t c) =
    u ⟨min t c, min_le_right t c⟩ / D t
  exact congrArg
    (fun z : ℝ => u ⟨min t c, min_le_right t c⟩ / D z) (min_eq_left ht)

/-- Any two coefficient-one raw model states coincide on the whole closed
ray. Neither rival is assumed positive, bounded, or to satisfy a fixed-point
equation. The only auxiliary cutoff premise X>0 has its numeric producer. -/
theorem normalized_raw_states_eq (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (U V : ContinuousMap (Iic (-X)) (ℝ × ℝ))
    (hU : ∀ x : Iic (-X),
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
        (U x).2 (Iic (-X)) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) (Iic (-X)) (x : ℝ))
    (hV : ∀ x : Iic (-X),
      HasDerivWithinAt
        (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).1)
        (V x).2 (Iic (-X)) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (V x).1) (Iic (-X)) (x : ℝ))
    (hUnorm : Tendsto
      (fun x : Iic (-X) => (U x).1 /
        (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)))
    (hVnorm : Tendsto
      (fun x : Iic (-X) => (V x).1 /
        (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) :
    U = V := by
  let p : ℝ → ℝ := fun t => t ^ 2 / 4 - ν / 2
  let u : ℝ → ℝ := fun t => (U ⟨min t (-X), min_le_right t (-X)⟩).1
  let up : ℝ → ℝ := fun t => (U ⟨min t (-X), min_le_right t (-X)⟩).2
  let v : ℝ → ℝ := fun t => (V ⟨min t (-X), min_le_right t (-X)⟩).1
  let vp : ℝ → ℝ := fun t => (V ⟨min t (-X), min_le_right t (-X)⟩).2
  have hp : ContinuousOn p (Iic (-X)) := by
    have hc : Continuous p := by dsimp only [p]; fun_prop
    exact hc.continuousOn
  have hUjets : ∀ x ∈ Iic (-X),
      HasDerivWithinAt u (up x) (Iic (-X)) x ∧
      HasDerivWithinAt up (p x * u x) (Iic (-X)) x := by
    intro x hx
    simpa only [u, up, p, min_eq_left hx] using hU ⟨x, hx⟩
  have hVjets : ∀ x ∈ Iic (-X),
      HasDerivWithinAt v (vp x) (Iic (-X)) x ∧
      HasDerivWithinAt vp (p x * v x) (Iic (-X)) x := by
    intro x hx
    simpa only [v, vp, p, min_eq_left hx] using hV ⟨x, hx⟩
  have hweight : ∀ x : Iic (-X), weight ν (x : ℝ) =
      Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4) := by
    intro x
    have hxle : (x : ℝ) ≤ -X := x.property
    have hx : (x : ℝ) < 0 := by linarith only [hxle, hX]
    rw [abs_of_neg hx]
    rfl
  have hUnorm' : Tendsto (fun x : Iic (-X) => (U x).1 / weight ν (x : ℝ))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    simpa only [hweight] using hUnorm
  have hVnorm' : Tendsto (fun x : Iic (-X) => (V x).1 / weight ν (x : ℝ))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    simpa only [hweight] using hVnorm
  have huRatio : Tendsto (fun t : ℝ => u t / weight ν t) atBot (𝓝 (1 : ℝ)) :=
    normalization_to_ambient (fun x : Iic (-X) => (U x).1) (weight ν) hUnorm'
  have hvRatio : Tendsto (fun t : ℝ => v t / weight ν t) atBot (𝓝 (1 : ℝ)) :=
    normalization_to_ambient (fun x : Iic (-X) => (V x).1) (weight ν) hVnorm'
  have hDpos : ∀ᶠ t : ℝ in atBot, 0 < weight ν t := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact weight_pos ν ht
  have hDne : ∀ᶠ t : ℝ in atBot, weight ν t ≠ 0 :=
    hDpos.mono (fun _ ht => ne_of_gt ht)
  have hvpos := eventually_pos_of_ratio_one v (weight ν) hDpos hvRatio
  have hvzero := tendsto_zero_of_ratio_limit v (weight ν) hDne
    (weight_tendsto_zero ν) hvRatio
  have hratio := ratio_limit_transfer u v (weight ν) hDne huRatio hvRatio
  have heq := normalized_common_ode_unique p u up v vp hp
    (fun x hx => (hUjets x hx).1) (fun x hx => (hUjets x hx).2)
    (fun x hx => (hVjets x hx).1) (fun x hx => (hVjets x hx).2)
    hvpos hvzero hratio
  apply ContinuousMap.ext
  intro x
  have hx := heq (x : ℝ) x.property
  simpa only [u, up, v, vp, min_eq_left x.property] using Prod.ext hx.1 hx.2

end GiantVortex.PrivateWeberRawUniqueness

end
