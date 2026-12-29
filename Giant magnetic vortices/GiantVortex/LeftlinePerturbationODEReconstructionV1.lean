module

public import GiantVortex.PrivateVolterraStateCalculus
public import GiantVortex.WeberActualRestrictions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reconstruct both actual perturbed ODE jets from a supplied literal
Volterra fixed point. The ratio has no derivative premise. The model cutoff
is any common numerical cutoff, not a parameter-dependent chosen radius. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PerturbationODEReconstruction

open WeberActualModelKernel PrivateWeightedVolterra PrivateVolterraStateCalculus

/-- Actual weighted L1 and the genuine integral equation produce the
continuous product state and both within-ray perturbed ODE jets. -/
theorem exists_state_of_actual_fixedPoint {ν κ X : ℝ}
    (hν : 0 < ν) (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D E : C(Iic (-κ), ℝ))
    (hDE : ∀ x : Iic (-κ),
      HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
      HasDerivWithinAt (clamp E)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * D x) (Iic (-κ)) (x : ℝ))
    (hcomp : ∀ x : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x ≤ D x ∧
      0 < D x ∧ D x ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ =>
      (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (w : Iic (-X) →ᵇ ℝ)
    (hweq : ∀ x : Iic (-X), w x = 1 + ∫ t : ℝ in Iic (x : ℝ),
      kernel D x t * clamp q t * extendBCF w t) :
    ∃ U : C(Iic (-X), ℝ × ℝ),
      (∀ x : Iic (-X),
        (U x).1 = clamp D x * w x ∧
        (U x).2 = clamp E x * w x +
          (∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t) /
            clamp D x) ∧
      (∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          ((((x : ℝ) ^ 2 / 4 - ν / 2) + q x) * (U x).1)
          (Iic (-X)) (x : ℝ)) := by
  have hbc : -X ≤ -κ := neg_le_neg hX
  let dR : C(Iic (-X), ℝ) := restrictContinuous hbc D
  let eR : C(Iic (-X), ℝ) := restrictContinuous hbc E
  have hdx (x : Iic (-X)) : dR x = clamp D (x : ℝ) := by
    rw [clamp_apply D (x.property.trans hbc)]
    rfl
  have hex (x : Iic (-X)) : eR x = clamp E (x : ℝ) := by
    rw [clamp_apply E (x.property.trans hbc)]
    rfl
  have hDne (x : Iic (-X)) : dR x ≠ 0 :=
    (hcomp ⟨(x : ℝ), x.property.trans hbc⟩).2.1.ne'
  let Jraw : ℝ → ℝ := fun y =>
    ∫ t : ℝ in Iic y, clamp D t ^ 2 * clamp q t * extendBCF w t
  have hJd (x : ℝ) (hx : x ≤ -X) : HasDerivWithinAt Jraw
      (clamp D x ^ 2 * clamp q x * extendBCF w x) (Iic (-X)) x :=
    first_primitive_hasDerivWithinAt hκone hX D (fun y => (hcomp y).2) q hq w hx
  have hJc : ContinuousOn Jraw (Iic (-X)) :=
    fun x hx => (hJd x hx).continuousWithinAt
  let J : C(Iic (-X), ℝ) :=
    ⟨fun x => Jraw x, continuousOn_iff_continuous_domRestrict.mp hJc⟩
  let wc : C(Iic (-X), ℝ) := w.toContinuousMap
  have hwd (x : Iic (-X)) : HasDerivWithinAt (clampScalar wc)
      ((dR x ^ 2)⁻¹ * J x) (Iic (-X)) (x : ℝ) := by
    have hd := (volterra_hasDerivWithinAt hν hκone hcut hX D hcomp q hq w
      x.property).const_add 1
    rw [hdx]
    apply hd.congr_of_mem ?_ x.property
    intro y hy
    simpa only [clampScalar, PrivateVolterraOperator.extend, extendBCF, clamp,
      min_eq_left hy, wc, BoundedContinuousFunction.coe_toContinuousMap] using hweq ⟨y, hy⟩
  have hJwithin (x : Iic (-X)) : HasDerivWithinAt (clampScalar J)
      (dR x ^ 2 * q x * wc x) (Iic (-X)) (x : ℝ) := by
    have hd := hJd x x.property
    rw [← hdx, clamp_apply q x.property] at hd
    simp only [extendBCF, min_eq_left x.property] at hd
    apply hd.congr_of_mem ?_ x.property
    intro y hy
    change Jraw (min y (-X)) = Jraw y
    rw [min_eq_left hy]
  have hdR (x : Iic (-X)) : HasDerivWithinAt (clampScalar dR)
      (eR x) (Iic (-X)) (x : ℝ) :=
    hasDerivWithinAt_clamp_restrict hbc D x.property
      (hDE ⟨(x : ℝ), x.property.trans hbc⟩).1
  have heR (x : Iic (-X)) : HasDerivWithinAt (clampScalar eR)
      (((x : ℝ) ^ 2 / 4 - ν / 2) * dR x) (Iic (-X)) (x : ℝ) :=
    hasDerivWithinAt_clamp_restrict hbc E x.property
      (hDE ⟨(x : ℝ), x.property.trans hbc⟩).2
  let U : C(Iic (-X), ℝ × ℝ) := state dR eR wc J hDne
  refine ⟨U, ?_, state_solution dR eR wc J q hDne hdR heR hwd hJwithin⟩
  intro x
  change dR x * w x = clamp D x * w x ∧
    eR x * w x + Jraw x / dR x = _
  rw [hdx, hex]
  exact ⟨rfl, rfl⟩

/-- The produced product formula transfers the two genuine normalization
limits without any derivative assumption on the ratio. -/
theorem normalized_position_tendsto_one {c : ℝ}
    (D : C(Iic c, ℝ)) (w : Iic c →ᵇ ℝ) (U : C(Iic c, ℝ × ℝ))
    (M : Iic c → ℝ)
    (hform : ∀ x : Iic c, (U x).1 = D x * w x)
    (hD : Tendsto (fun x : Iic c => D x / M x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 (1 : ℝ)))
    (hw : Tendsto w (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) :
    Tendsto (fun x : Iic c => (U x).1 / M x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
  have hlim := hD.mul hw
  simp only [one_mul] at hlim
  apply hlim.congr
  intro x
  rw [hform]
  ring

end GiantVortex.PerturbationODEReconstruction

end
