module

public import GiantVortex.ExteriorBesselGreenResponse
public import GiantVortex.ExteriorCoefficientLimits
public import GiantVortex.ExteriorBesselGreenIdentification
public import GiantVortex.ExteriorBesselPolynomialSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Actual Wronskian limits of the normalized terminal Green representation. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

/-- Differentiating the actual terminal representation gives its prescribed
Wronskian coefficient plus a genuinely convergent growing-mode tail. -/
theorem normalized_volterra_coefficient_limit {R Y c A : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {F : ℝ → ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y)
    (hqR : 1 ≤ (q : ℝ) * R) (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici Y))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + c) * t))
    (B : ℝ) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let g : ℝ → ℝ := fun x => g₀ (R + x)
    let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
    ∀ u v : ℝ → ℝ,
      (∀ x ∈ Ici Y, HasDerivWithinAt u (v x) (Ici Y) x) →
      (∀ x ∈ Ici Y, u x = B * f x +
        ∫ t in Ici x, (R + t) * (f x * g t - g x * f t) * F t) →
      IntegrableOn (fun t => (R + t) * g t * F t) (Ici Y) ∧
      (∀ x ∈ Ici Y, (R + x) * (u x * gp x - v x * g x) =
        B + ∫ t in Ici x, (R + t) * g t * F t) ∧
      Tendsto (fun x : Ici Y => (R + (x : ℝ)) *
        (u x * gp x - v x * g x)) atTop (𝓝 B) := by
  intro f₀ g₀ f g gp u v hdu huv
  let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
  let a : ℝ → ℝ := fun t => (R + t) * g t * F t
  let b : ℝ → ℝ := fun t => (R + t) * f t * F t
  let U₀ : ℝ → ℝ := fun x => f x * (∫ t in Ici x, a t) - g x * (∫ t in Ici x, b t)
  let U₁ : ℝ → ℝ := fun x => fp x * (∫ t in Ici x, a t) - gp x * (∫ t in Ici x, b t)
  have hia : IntegrableOn a (Ici Y) :=
    (normalized_mode_tails_integrable q ν hR hY hqR hc hA hF hFb).2
  have hresponse : ∀ x ∈ Ici Y, HasDerivWithinAt U₀ (U₁ x) (Ici Y) x :=
    (normalized_green_response_derivatives q ν hR hY hqR hc hA hF hFb).1
  have hval (x : ℝ) (hx : x ∈ Ici Y) : u x = B * f x + U₀ x := by
    rw [huv x hx]
    exact congrArg (fun t : ℝ => B * f x + t)
      (normalized_green_response_integral q ν hR hY hqR hc hA hF hFb x hx).2.symm
  have hcoef (x : ℝ) (hx : x ∈ Ici Y) :
      (R + x) * (u x * gp x - v x * g x) = B + ∫ t in Ici x, a t := by
    have hmode := translated_normalized_mode_derivatives q ν
      (zero_lt_one.trans_le hR) hY x hx
    have hcand : HasDerivWithinAt (fun t => B * f t + U₀ t)
        (B * fp x + U₁ x) (Ici Y) x :=
      ((hmode.1).const_mul B).add (hresponse x hx)
    have heder : HasDerivWithinAt u (B * fp x + U₁ x) (Ici Y) x :=
      hcand.congr_of_mem hval hx
    have hv : v x = B * fp x + U₁ x :=
      ((hdu x hx).derivWithin (uniqueDiffOn_Ici Y x hx)).symm.trans
        (heder.derivWithin (uniqueDiffOn_Ici Y x hx))
    have hW : f x * gp x - fp x * g x = 1 / (R + x) := hmode.2.2.2.2
    rw [hval x hx, hv]
    calc
      _ = (R + x) * (f x * gp x - fp x * g x) * (B + ∫ t in Ici x, a t) := by
        dsimp only [U₀, U₁]
        ring
      _ = _ := by
        rw [hW]
        field_simp [(add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (hY.trans hx)).ne']
  refine ⟨hia, hcoef, ?_⟩
  have ht : Tendsto (fun x : ℝ => ∫ t in Ici x, a t) atTop (𝓝 0) := by
    simpa only [id_eq] using (tendsto_integral_Ici_zero (f := a) tendsto_id)
  have ht' : Tendsto (fun x : ℝ => B + ∫ t in Ici x, a t) atTop (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  exact (tendsto_comp_val_Ici_atTop.mpr ht').congr (fun x => (hcoef x x.property).symm)

/-- The public raw magnetic observable is exactly one over n times the
normalized order-one Wronskian coordinate. -/
theorem exterior_magnetic_coefficient_normalized (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    (n : ℝ) * exteriorMagneticWronskianCoefficient n hn R z y =
      ((R : ℝ) + (y : ℝ)) *
        (PairedHalfLineC2.fieldG z 0 y *
          deriv (fun v : ℝ => I 1 (Real.sqrt 2 * v)) ((R : ℝ) + (y : ℝ)) -
          PairedHalfLineC2.fieldG z 1 y * I 1 (Real.sqrt 2 * ((R : ℝ) + (y : ℝ)))) := by
  let u := exteriorRadialCoordinate R Y y
  have hdRaw : deriv (fun v : ℝ => v * I 1 (Real.sqrt 2 * v)) (u : ℝ) =
      Real.sqrt 2 * (u : ℝ) * I 0 (Real.sqrt 2 * (u : ℝ)) := by
    simpa only [exteriorMagneticRate, i0] using (hasDerivAt_i1 exteriorMagneticRate u).deriv
  have hdNorm : deriv (fun v : ℝ => I 1 (Real.sqrt 2 * v)) (u : ℝ) =
      Real.sqrt 2 * I 0 (Real.sqrt 2 * (u : ℝ)) - I 1 (Real.sqrt 2 * (u : ℝ)) / (u : ℝ) := by
    simpa only [exteriorMagneticRate, i0] using (hasDerivAt_normalized_i1 exteriorMagneticRate u).deriv
  change (n : ℝ) * (((u : ℝ) / (n : ℝ) * PairedHalfLineC2.fieldG z 0 y *
      deriv (fun v : ℝ => v * I 1 (Real.sqrt 2 * v)) (u : ℝ) -
      ((PairedHalfLineC2.fieldG z 0 y + (u : ℝ) * PairedHalfLineC2.fieldG z 1 y) / (n : ℝ)) *
        ((u : ℝ) * I 1 (Real.sqrt 2 * (u : ℝ)))) / (u : ℝ)) =
    (u : ℝ) * (PairedHalfLineC2.fieldG z 0 y *
      deriv (fun v : ℝ => I 1 (Real.sqrt 2 * v)) (u : ℝ) -
      PairedHalfLineC2.fieldG z 1 y * I 1 (Real.sqrt 2 * (u : ℝ)))
  rw [hdRaw, hdNorm]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', u.property.ne']
  ring

/-- The scalar public observable is already the normalized order-zero coordinate. -/
theorem exterior_scalar_coefficient_normalized (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    exteriorScalarWronskianCoefficient R z y =
      ((R : ℝ) + (y : ℝ)) *
        (PairedHalfLineC2.fieldH z 0 y *
          deriv (fun v : ℝ => I 0 (Real.sqrt (2 * (β : ℝ)) * v)) ((R : ℝ) + (y : ℝ)) -
          PairedHalfLineC2.fieldH z 1 y * I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (y : ℝ)))) := by
  rfl

end GiantVortex.ModifiedBessel

namespace GiantVortex

/-- Every actual Volterra output has the prescribed raw Bessel coefficients,
without requiring that the input be a fixed point or lie in a chosen ball. -/
theorem exteriorVolterraRelation_coefficients {ρ : ℝ} (hρ : 0 < ρ)
    (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hR : 1 ≤ (R : ℝ)) (hmR : 1 ≤ Real.sqrt 2 * (R : ℝ))
    (hμR : 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ))
    (n : ℕ) (hn : 0 < n) (A B : ℝ) (z w : ExteriorC2Space β Y)
    (hrel : ExteriorVolterraRelation n hn R A B z w) :
    ExteriorBesselCoefficients n hn R A B w := by
  let G := HalfLineC1.extend (PairedHalfLineC2.fieldG z 0)
  let H := HalfLineC1.extend (PairedHalfLineC2.fieldH z 0)
  let FG : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let FH : ℝ → ℝ := fun t => -(G t ^ 2 - G t ^ 2 * H t +
    3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
  let AG := (4 * ‖z‖ ^ 2 + 2 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ))
  let AH := (13 * ‖z‖ ^ 2 + 5 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ))
  have hAG : 0 ≤ AG := by positivity
  have hAH : 0 ≤ AH := by positivity
  have hcG : ContinuousOn FG (Ici (Y : ℝ)) :=
    (((continuous_const.mul G.continuous).mul H.continuous).add
      ((continuous_const.mul G.continuous).mul (H.continuous.pow 2))).continuousOn
  have hcH : ContinuousOn FH (Ici (Y : ℝ)) :=
    ((((G.continuous.pow 2).sub ((G.continuous.pow 2).mul H.continuous)).add
      (continuous_const.mul (H.continuous.pow 2))).sub
        (continuous_const.mul (H.continuous.pow 3))).neg.continuousOn
  have hb (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) :
      |FG t| ≤ AG * Real.exp (-(Real.sqrt 2 + ρ) * t) ∧
      |FH t| ≤ AH * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t) := by
    obtain ⟨_, hbG, hbH⟩ := ExteriorPolynomial.source_bounds_uniform β Y z hρ hgap ⟨t, ht⟩
    have hGt : G t = PairedHalfLineC2.fieldG z 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    have hHt : H t = PairedHalfLineC2.fieldH z 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    constructor
    · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos ((Real.sqrt 2 + ρ) * t))).mpr
      simpa only [FG, AG, hGt, hHt, mul_comm] using hbG
    · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos ((Real.sqrt (2 * (β : ℝ)) + ρ) * t))).mpr
      simpa only [FH, AH, hGt, hHt, abs_neg, mul_comm] using hbH
  let KG : ℝ → ℝ → ℝ := fun x t => ((R : ℝ) + t) *
    ((∫ s in Ioi (0 : ℝ), Real.cosh s *
      Real.exp (-(Real.sqrt 2 * ((R : ℝ) + x)) * Real.cosh s)) *
      ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + t)) -
    ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + x)) *
      (∫ s in Ioi (0 : ℝ), Real.cosh s *
        Real.exp (-(Real.sqrt 2 * ((R : ℝ) + t)) * Real.cosh s)))
  let KH : ℝ → ℝ → ℝ := fun x t => ((R : ℝ) + t) *
    ((∫ s in Ioi (0 : ℝ),
      Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x)) * Real.cosh s)) *
      ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + t)) -
    ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x)) *
      (∫ s in Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + t)) * Real.cosh s)))
  have hrep (y : Ici (Y : ℝ)) :
      PairedHalfLineC2.fieldG w 0 y = (n : ℝ) * A *
        (∫ t in Ioi (0 : ℝ), Real.cosh t *
          Real.exp (-(Real.sqrt 2 * ((R : ℝ) + (y : ℝ))) * Real.cosh t)) +
          ∫ t in Ici (y : ℝ), KG y t * FG t ∧
      PairedHalfLineC2.fieldH w 0 y = B *
        (∫ t in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (y : ℝ))) * Real.cosh t)) +
          ∫ t in Ici (y : ℝ), KH y t * FH t := by
    have hiG : IntegrableOn (fun t => KG y t * FG t) (Ici (y : ℝ)) := by
      simpa only [KG, exteriorMagneticRate, Fin.val_one, pow_one] using
        (ModifiedBessel.normalized_green_response_integral exteriorMagneticRate 1
          hR Y.property.le hmR hρ hAG hcG (fun t ht => (hb t ht).1) y y.property).1
    have hiH : IntegrableOn (fun t => KH y t * FH t) (Ici (y : ℝ)) := by
      simpa only [KH, exteriorScalarRate, Fin.val_zero, pow_zero, one_mul] using
        (ModifiedBessel.normalized_green_response_integral (exteriorScalarRate β) 0
          hR Y.property.le hμR hρ hAH hcH (fun t ht => (hb t ht).2) y y.property).1
    have heG (s : Ici (Y : ℝ)) :
        (n : ℝ) / ((R : ℝ) + (y : ℝ)) * exteriorMagneticIntegrand n hn R z y s =
          if (y : ℝ) ≤ (s : ℝ) then KG y s * FG s else 0 := by
      rw [exterior_magnetic_integrand_normalized, exterior_normalized_magnetic_kernel_literal]
      simp only [KG, FG, G, H, HalfLineC1.extend_coe]
    have heH (s : Ici (Y : ℝ)) :
        (-1 : ℝ) * exteriorScalarIntegrand n hn R z y s =
          if (y : ℝ) ≤ (s : ℝ) then KH y s * FH s else 0 := by
      rw [exterior_scalar_integrand_normalized, exterior_scalar_kernel_literal]
      simp only [KH, FH, G, H, HalfLineC1.extend_coe]
      split_ifs <;> ring
    have hc : (n : ℝ) / ((R : ℝ) + (y : ℝ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
        (add_pos R.property (Y.property.trans_le y.property)).ne'
    obtain ⟨_, hvRawG⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
      (exteriorMagneticIntegrand n hn R z y) (fun t => KG y t * FG t) hc heG hiG
    obtain ⟨_, hvRawH⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
      (exteriorScalarIntegrand n hn R z y) (fun t => KH y t * FH t)
      (by norm_num : (-1 : ℝ) ≠ 0) heH hiH
    have hypos := add_pos R.property (Y.property.trans_le y.property)
    constructor
    · have he := congrArg (fun t : ℝ => (n : ℝ) / ((R : ℝ) + (y : ℝ)) * t)
        (hrel y).2.2.1
      rw [mul_add, hvRawG, ModifiedBessel.exteriorMagneticDecay_eq_literal] at he
      have hl : (n : ℝ) / ((R : ℝ) + (y : ℝ)) * exteriorMagneticRaw n hn R w y =
          PairedHalfLineC2.fieldG w 0 y := by
        dsimp only [exteriorMagneticRaw, ContinuousMap.coe_mk]
        field_simp [Nat.cast_ne_zero.mpr hn.ne', hypos.ne']
      rw [hl] at he
      have halg (u f : ℝ) (hu : u ≠ 0) :
          (n : ℝ) / u * (A * (u * f)) = (n : ℝ) * A * f := by
        field_simp
      dsimp only [exteriorRadialCoordinate, exteriorMagneticRate, ContinuousMap.coe_mk] at he
      simpa only [halg _ _ hypos.ne'] using he
    · rw [(hrel y).2.2.2, ModifiedBessel.exteriorScalarDecay_eq_literal]
      rw [neg_one_mul] at hvRawH
      dsimp only [exteriorScalarRate, exteriorRadialCoordinate, ContinuousMap.coe_mk]
      rw [← hvRawH]
      ring
  have hdG (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :=
    PairedHalfLineC2.hasDerivWithinAt_fieldG w 0 ⟨x, hx⟩
  have hdH (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :=
    PairedHalfLineC2.hasDerivWithinAt_fieldH w 0 ⟨x, hx⟩
  have hlimG := (ModifiedBessel.normalized_volterra_coefficient_limit exteriorMagneticRate 1
    hR Y.property.le hmR hρ hAG hcG (fun t ht => (hb t ht).1) ((n : ℝ) * A)
    (HalfLineC1.extend (PairedHalfLineC2.fieldG w 0))
    (HalfLineC1.extend (PairedHalfLineC2.fieldG w 1))
    (fun x hx => by
      rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldG w 1) ⟨x, hx⟩]
      exact hdG x hx)
    (fun x hx => by
      rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldG w 0) ⟨x, hx⟩]
      simpa only [exteriorMagneticRate, Fin.val_one, pow_one, KG]
        using (hrep ⟨x, hx⟩).1)).2.2
  have hlimH := (ModifiedBessel.normalized_volterra_coefficient_limit (exteriorScalarRate β) 0
    hR Y.property.le hμR hρ hAH hcH (fun t ht => (hb t ht).2) B
    (HalfLineC1.extend (PairedHalfLineC2.fieldH w 0))
    (HalfLineC1.extend (PairedHalfLineC2.fieldH w 1))
    (fun x hx => by
      rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldH w 1) ⟨x, hx⟩]
      exact hdH x hx)
    (fun x hx => by
      rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldH w 0) ⟨x, hx⟩]
      simpa only [exteriorScalarRate, Fin.val_zero, pow_zero, one_mul, KH]
        using (hrep ⟨x, hx⟩).2)).2.2
  have hmag : Tendsto (fun y : Ici (Y : ℝ) =>
      (n : ℝ) * exteriorMagneticWronskianCoefficient n hn R w y) atTop (𝓝 ((n : ℝ) * A)) := by
    simpa only [ModifiedBessel.exterior_magnetic_coefficient_normalized,
      HalfLineC1.extend_coe, exteriorMagneticRate, Fin.val_one] using hlimG
  constructor
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have ht := hmag.div_const (n : ℝ)
    simpa only [mul_div_cancel_left₀ _ hn0] using ht
  · change Tendsto (fun y : Ici (Y : ℝ) => exteriorScalarWronskianCoefficient R w y) atTop (𝓝 B)
    simpa only [ModifiedBessel.exterior_scalar_coefficient_normalized,
      HalfLineC1.extend_coe, exteriorScalarRate, Fin.val_zero] using hlimH

end GiantVortex
end
