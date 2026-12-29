module

public import GiantVortex.WeberGaussianUniformSlope
public import GiantVortex.PrivateGaussianValueLogAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform Gaussian source errors for the SAME general weighted-L1 state,
chosen before the Gaussian parameters. Every analytic input below is an
explicit output of the genuine whole-ray model and finite-mass producer. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberGaussianMass

open WeberActualModelKernel

@[expose] noncomputable def modelRelativeCoefficient (ν : ℝ) : ℝ :=
  8 * |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| / 7

@[expose] noncomputable def modelLogCoefficient (ν : ℝ) : ℝ :=
  18 * |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| / 5

@[expose] noncomputable def omegaCoefficient (c Cq : ℝ) : ℝ :=
  (8 * Cq / c) * exp (8 * Cq / c)

@[expose] noncomputable def slopeCoefficient (c Cq : ℝ) : ℝ :=
  (81 / 25 : ℝ) * Cq * exp (8 * Cq / c) / (c + 1 / 2)

@[expose] noncomputable def recessiveCoefficient (ν c Cq : ℝ) : ℝ :=
  max (modelRelativeCoefficient ν + (1 + modelRelativeCoefficient ν) * omegaCoefficient c Cq)
    (modelLogCoefficient ν + 2 * slopeCoefficient c Cq / c)

@[expose] noncomputable def matchingCoefficient (ν c Cq : ℝ) : ℝ :=
  2 + 41 * recessiveCoefficient ν c Cq + 4 * ν

theorem recessiveCoefficient_nonneg (ν : ℝ) {c Cq : ℝ} (hc : 0 < c) (hCq : 0 < Cq) :
    0 ≤ recessiveCoefficient ν c Cq := by
  dsimp only [recessiveCoefficient, modelRelativeCoefficient, modelLogCoefficient,
    omegaCoefficient, slopeCoefficient]
  positivity

theorem matchingCoefficient_pos {ν c Cq : ℝ} (hν : 0 < ν) (hc : 0 < c) (hCq : 0 < Cq) :
    0 < matchingCoefficient ν c Cq := by
  have hE := recessiveCoefficient_nonneg ν hc hCq
  dsimp only [matchingCoefficient]
  linarith only [hν, hE]

theorem same_state_gaussian_errors (ν : Ioi (0 : ℝ)) :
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
      ∀ (X : ℝ), κ ≤ X → ∀ (q : C(Iic (-X), ℝ))
        (w : Iic (-X) →ᵇ ℝ) (U : C(Iic (-X), ℝ × ℝ)),
      (∀ x : Iic (-X),
        (U x).1 = clamp D x * w x ∧
        (U x).2 = clamp E x * w x +
          (∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t) / clamp D x) →
      (∀ x : Iic (-X), |(U x).1 / clamp D x - 1| ≤
        16 * mass q x * exp (16 * mass q x)) →
      ‖w‖ ≤ exp (16 * mass q (-X)) →
      ∀ c Cq : ℝ, 0 < c → 0 < Cq →
      (∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2)) →
      ∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
        0 < (U x).1 ∧
        |(U x).1 / (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)) - 1| ≤
          recessiveCoefficient (ν : ℝ) c Cq / |(x : ℝ)| ^ 2 ∧
        |(U x).2 / (U x).1 - (a / (x : ℝ) - (x : ℝ) / 2)| ≤
          recessiveCoefficient (ν : ℝ) c Cq / |(x : ℝ)| ^ 3 := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm X hX q w U hform herr hnormw c Cq hc hCq hq
  have hκone : 1 ≤ κ := (PrivateWeberModelCutoff.model_cutoff_estimates ν).1
  have hcomp := scalar_model_comparison ν D E hDE hnorm
  have hdpos : ∀ t : ℝ, 0 < clamp D t := clamp_pos D (fun y => (hcomp y).2.1)
  have hratio (x : Iic (-X)) : (U x).1 / clamp D x = w x := by
    rw [(hform x).1]
    exact mul_div_cancel_left₀ (w x) (hdpos x).ne'
  have hwerr : ∀ x : Iic (-X), |w x - 1| ≤ 16 * mass q x * exp (16 * mass q x) := by
    intro x
    simpa only [hratio x] using herr x
  have hbounds := solver_gaussian_bounds hc hCq (hκone.trans hX) q hq w hwerr hnormw
  have hslope := eventual_first_slope_gaussian_uniform hc hCq hκone hX D hcomp q hq w hbounds.1
  let Cm : ℝ := modelRelativeCoefficient (ν : ℝ)
  let Cl : ℝ := modelLogCoefficient (ν : ℝ)
  let Kw : ℝ := omegaCoefficient c Cq
  let Ks : ℝ := slopeCoefficient c Cq
  have hCm : 0 ≤ Cm := by dsimp only [Cm, modelRelativeCoefficient]; positivity
  have hCl : 0 ≤ Cl := by dsimp only [Cl, modelLogCoefficient]; positivity
  have hKw : 0 ≤ Kw := by dsimp only [Kw, omegaCoefficient]; positivity
  have hKs : 0 ≤ Ks := by dsimp only [Ks, slopeCoefficient]; positivity
  let V : C(Iic (-κ), ℝ × ℝ) :=
    ⟨fun x => (D x, E x), D.continuous.prodMk E.continuous⟩
  have hraw := PrivateWeberModelAsymptotics.model_weber_raw_estimates ν V ⟨hDE, hnorm⟩
  have hcut : ∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
      |2 * Kw| ≤ (1 : ℝ) * (x : ℝ) ^ 2 :=
    tendsto_comap.eventually
      (eventually_abs_le_mul_square_atBot (2 * Kw) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hslope, hcut] with x hs hxcut
  have hxκ : (x : ℝ) ≤ -κ := x.property.trans (neg_le_neg hX)
  have hxneg : (x : ℝ) < 0 := hxκ.trans_lt (neg_neg_of_pos (zero_lt_one.trans_le hκone))
  have hrone : 1 ≤ |(x : ℝ)| := by rw [abs_of_neg hxneg]; linarith only [hxκ, hκone]
  have hmpos : 0 < rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4) :=
    mul_pos (rpow_pos_of_pos (abs_pos.mpr hxneg.ne) _) (exp_pos _)
  have hmodel := hraw ⟨(x : ℝ), hxκ⟩
  dsimp only [V] at hmodel
  have hm : |clamp D x / (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)) - 1| ≤
      Cm / |(x : ℝ)| ^ 2 := by
    rw [clamp_apply D hxκ]
    have he : Cm / |(x : ℝ)| ^ 2 = 8 * |a * (a - 1)| / (7 * (x : ℝ) ^ 2) := by
      dsimp only [Cm, modelRelativeCoefficient, a]
      rw [sq_abs]
      ring
    rw [he]
    exact hmodel.2.2.1
  have hl : |clamp E x / clamp D x - (a / (x : ℝ) - (x : ℝ) / 2)| ≤
      Cl / |(x : ℝ)| ^ 3 := by
    rw [clamp_apply D hxκ, clamp_apply E hxκ]
    have he : Cl / |(x : ℝ)| ^ 3 = 18 * |a * (a - 1)| / (5 * |(x : ℝ)| ^ 3) := by
      dsimp only [Cl, modelLogCoefficient, a]
      ring
    rw [he]
    exact hmodel.2.2.2
  have hcut' : 2 * Kw ≤ |(x : ℝ)| ^ 2 := by
    have ht : 2 * Kw ≤ (x : ℝ) ^ 2 :=
      (le_abs_self (2 * Kw)).trans (by simpa only [one_mul] using hxcut)
    simpa only [sq_abs] using ht
  have hs' : |(clamp D x ^ 2)⁻¹ *
      ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t| ≤
      Ks * exp (-c * |(x : ℝ)| ^ 2) / |(x : ℝ)| := by
    simpa only [Ks, slopeCoefficient, sq_abs] using hs
  have ho : |w x - 1| ≤ Kw * exp (-c * |(x : ℝ)| ^ 2) / |(x : ℝ)| ^ 2 := by
    simpa only [Kw, omegaCoefficient, sq_abs] using hbounds.2 x
  have hp := PrivateGaussianValueLogAlgebra.value_log_transfer_bound
    |(x : ℝ)| c Cm Cl Kw Ks (clamp D x) (clamp E x)
    (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)) (w x)
    ((clamp D x ^ 2)⁻¹ * ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t)
    (a / (x : ℝ) - (x : ℝ) / 2) hrone hc hCm hCl hKw hKs (hdpos x) hmpos hcut' hm hl ho hs'
  have hv : (U x).2 = clamp E x * w x + clamp D x *
      ((clamp D x ^ 2)⁻¹ * ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF w t) := by
    rw [(hform x).2]
    field_simp [(hdpos x).ne']
  refine ⟨?_, ?_, ?_⟩
  · simpa only [(hform x).1] using hp.1
  · rw [(hform x).1]
    exact hp.2.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [hv, (hform x).1]
    exact hp.2.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) 3))

end GiantVortex.WeberGaussianMass

end
