module

public import GiantVortex.PrivateWeightedVolterraSolution
public import GiantVortex.PrivateVolterraStateCalculus
public import GiantVortex.WeberActualRestrictions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual normalized Weber state D*w, built from arbitrary continuous
weighted-L1 q, with its closed-ray first jet and literal source mass estimate. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberFiniteMassState

open WeberActualModelKernel PrivateWeightedVolterra PrivateVolterraStateCalculus

theorem exists_normalized_state (ν : Ioi (0 : ℝ)) :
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
      IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)) →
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
        ‖w‖ ≤ exp (16 * ∫ t : ℝ in Iic (-X), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm X hX q hq
  obtain ⟨hcomp, hK, hKn, _hKd, hKz, hKb⟩ :=
    normalized_scalar_kernel_bounds ν D E hDE hnorm
  have hcutoff := PrivateWeberModelCutoff.model_cutoff_estimates ν
  have hκone : 1 ≤ κ := hcutoff.1
  have hcut : 2 * (ν : ℝ) ≤ κ ^ 2 := hcutoff.2.2.1
  have hbc : -X ≤ -κ := neg_le_neg hX
  have hb : ∀ x ≤ -X, ∀ t ≤ -X, ‖kernel D x t‖ ≤ 16 * weight t := by
    intro x hx t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hKn x t)]
    simpa only [weight, div_eq_mul_inv] using hKb X hX t x ht hx
  obtain ⟨w, hweq, hwtail, hwerr, _hwuniq, hwnorm⟩ :=
    PrivateWeightedVolterraSolution.exists_unique_solution (kernel D) q hK hb
      (fun x _ t ht => hKz x t ht) hq
  let dR : C(Iic (-X), ℝ) := restrictContinuous hbc D
  let eR : C(Iic (-X), ℝ) := restrictContinuous hbc E
  have hdx (x : Iic (-X)) : dR x = clamp D (x : ℝ) := by
    rw [clamp_apply D (x.property.trans hbc)]
    rfl
  have hex (x : Iic (-X)) : eR x = clamp E (x : ℝ) := by
    rw [clamp_apply E (x.property.trans hbc)]
    rfl
  have hDne (x : Iic (-X)) : dR x ≠ 0 := by
    exact (hcomp ⟨(x : ℝ), x.property.trans hbc⟩).2.1.ne'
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
    have hd := (volterra_hasDerivWithinAt ν.property hκone hcut hX D hcomp q hq w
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
      (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * dR x) (Iic (-X)) (x : ℝ) :=
    hasDerivWithinAt_clamp_restrict hbc E x.property
      (hDE ⟨(x : ℝ), x.property.trans hbc⟩).2
  let U : C(Iic (-X), ℝ × ℝ) := state dR eR wc J hDne
  have hratio (x : Iic (-X)) : (U x).1 / clamp D x = w x := by
    change dR x * w x / clamp D x = w x
    rw [← hdx]
    exact mul_div_cancel_left₀ (w x) (hDne x)
  refine ⟨w, U, hweq, ?_, ?_, ?_, ?_, hwnorm⟩
  · intro x
    change dR x * w x = clamp D x * w x ∧
      eR x * w x + Jraw x / dR x = _
    rw [hdx, hex]
    exact ⟨rfl, rfl⟩
  · exact state_solution dR eR wc J q hDne hdR heR hwd hJwithin
  · simpa only [hratio] using hwtail
  · intro x
    rw [hratio]
    exact hwerr x

end GiantVortex.WeberFiniteMassState

end
