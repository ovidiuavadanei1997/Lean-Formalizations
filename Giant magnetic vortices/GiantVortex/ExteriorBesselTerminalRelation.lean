module

public import GiantVortex.ExteriorBesselTerminalRepresentation
public import GiantVortex.ExteriorBesselVolterraCoefficients
public import GiantVortex.ExteriorEquations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual finite-norm classical exterior fields satisfy the literal terminal
Volterra relation with their prescribed raw Wronskian coefficients. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

/-- The actual finite weighted carrier supplies bounded values and derivatives
without a separate decay or boundedness premise, including the closed cutoff. -/
theorem exterior_carrier_jets_bounded (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    (z : ExteriorC2Space β Y) (j : Fin 3) (x : ℝ) (hx : (Y : ℝ) ≤ x) :
    |HalfLineC1.extend (PairedHalfLineC2.fieldG z j) x| ≤ ‖z‖ ∧
      |HalfLineC1.extend (PairedHalfLineC2.fieldH z j) x| ≤ ‖z‖ := by
  have hweight (p : ℝ) (hp : 0 ≤ p) : Real.exp (-p * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp)
      (Y.property.le.trans hx))
  constructor
  · calc
      |HalfLineC1.extend (PairedHalfLineC2.fieldG z j) x| =
          |PairedHalfLineC2.fieldG z j ⟨x, hx⟩| :=
        congrArg abs (HalfLineC1.extend_coe (PairedHalfLineC2.fieldG z j) ⟨x, hx⟩)
      _ ≤ ‖z‖ * Real.exp (-Real.sqrt 2 * x) := PairedHalfLineC2.fieldG_abs_le_exp z j ⟨x, hx⟩
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) (hweight _ (Real.sqrt_nonneg _))
  · calc
      |HalfLineC1.extend (PairedHalfLineC2.fieldH z j) x| =
          |PairedHalfLineC2.fieldH z j ⟨x, hx⟩| :=
        congrArg abs (HalfLineC1.extend_coe (PairedHalfLineC2.fieldH z j) ⟨x, hx⟩)
      _ ≤ ‖z‖ * Real.exp (-Real.sqrt (2 * (β : ℝ)) * x) :=
        PairedHalfLineC2.fieldH_abs_le_exp z j ⟨x, hx⟩
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) (hweight _ (Real.sqrt_nonneg _))

/-- The order-one and order-zero terminal identities need only bounded first
jets and the excess forcing decay, before any sharp weighted membership. -/
theorem exterior_terminal_pair {ρ M AG AH : ℝ} (hρ : 0 < ρ)
    (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (hR : 1 ≤ (R : ℝ)) (hmR : 1 ≤ Real.sqrt 2 * (R : ℝ))
    (hμR : 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ))
    (n : ℕ) (A B : ℝ) (G H G1 H1 FG FH : ℝ → ℝ)
    (hAG : 0 ≤ AG) (hAH : 0 ≤ AH)
    (hcG : ContinuousOn FG (Ici (Y : ℝ))) (hcH : ContinuousOn FH (Ici (Y : ℝ)))
    (hb : ∀ t ∈ Ici (Y : ℝ), |FG t| ≤ AG * Real.exp (-(Real.sqrt 2 + ρ) * t) ∧
      |FH t| ≤ AH * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t))
    (hdG : ∀ x ∈ Ici (Y : ℝ), HasDerivWithinAt G (G1 x) (Ici (Y : ℝ)) x)
    (hdH : ∀ x ∈ Ici (Y : ℝ), HasDerivWithinAt H (H1 x) (Ici (Y : ℝ)) x)
    (hddG : ∀ x ∈ Ici (Y : ℝ), HasDerivWithinAt G1 ((-1 / ((R : ℝ) + x)) * G1 x +
      (2 + 1 / ((R : ℝ) + x) ^ 2) * G x + FG x) (Ici (Y : ℝ)) x)
    (hddH : ∀ x ∈ Ici (Y : ℝ), HasDerivWithinAt H1 ((-1 / ((R : ℝ) + x)) * H1 x +
      (2 * (β : ℝ)) * H x + FH x) (Ici (Y : ℝ)) x)
    (hjets : ∀ x ∈ Ici (Y : ℝ), (|G x| ≤ M ∧ |G1 x| ≤ M) ∧ (|H x| ≤ M ∧ |H1 x| ≤ M))
    (hlimG : Tendsto (fun x : Ici (Y : ℝ) => ((R : ℝ) + (x : ℝ)) *
      (G x * deriv (fun v : ℝ => ModifiedBessel.I 1 (Real.sqrt 2 * v)) ((R : ℝ) + (x : ℝ)) -
        G1 x * ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + (x : ℝ))))) atTop (𝓝 ((n : ℝ) * A)))
    (hlimH : Tendsto (fun x : Ici (Y : ℝ) => ((R : ℝ) + (x : ℝ)) *
      (H x * deriv (fun v : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * v))
        ((R : ℝ) + (x : ℝ)) -
        H1 x * ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (x : ℝ))))) atTop (𝓝 B)) :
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
  ∀ y ∈ Ici (Y : ℝ),
    (IntegrableOn (fun t => KG y t * FG t) (Ici y) ∧
      G y = (n : ℝ) * A * (∫ s in Ioi (0 : ℝ), Real.cosh s *
        Real.exp (-(Real.sqrt 2 * ((R : ℝ) + y)) * Real.cosh s)) +
        ∫ t in Ici y, KG y t * FG t) ∧
    (IntegrableOn (fun t => KH y t * FH t) (Ici y) ∧
      H y = B * (∫ s in Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + y)) * Real.cosh s)) +
        ∫ t in Ici y, KH y t * FH t) := by
  intro KG KH y hy
  have hm4 : Real.sqrt (2 : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ4 : Real.sqrt (2 * (β : ℝ)) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  constructor
  · have h := ModifiedBessel.normalized_terminal_variation exteriorMagneticRate 1
      hR Y.property.le hm4 hmR hρ hAG hcG (fun t ht => (hb t ht).1) hdG
      (fun x hx => by
        simpa only [exteriorMagneticRate, Fin.val_one, Nat.cast_one, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hddG x hx)
      (fun x hx => (hjets x hx).1) ((n : ℝ) * A) hlimG y hy
    simpa only [KG, exteriorMagneticRate, Fin.val_one, pow_one] using h
  · have hβ : 0 ≤ 2 * (β : ℝ) := mul_nonneg (by norm_num) β.property.1.le
    have h := ModifiedBessel.normalized_terminal_variation (exteriorScalarRate β) 0
      hR Y.property.le hμ4 hμR hρ hAH hcH (fun t ht => (hb t ht).2) hdH
      (fun x hx => by
        simpa only [exteriorScalarRate, Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
          zero_div, add_zero, Real.sq_sqrt hβ] using hddH x hx)
      (fun x hx => (hjets x hx).2) B hlimH y hy
    simpa only [KH, exteriorScalarRate, Fin.val_zero, pow_zero, one_mul] using h

/-- Transport the normalized formulas back to the literal subtype measure,
including the scalar minus sign and the magnetic radial factor. -/
theorem exterior_relation_of_terminal_pair (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (n : ℕ) (hn : 0 < n) (A B : ℝ) (z : ExteriorC2Space β Y) (G H : ℝ → ℝ)
    (hz : ∀ x : Ici (Y : ℝ), PairedHalfLineC2.fieldG z 0 x = G x ∧
      PairedHalfLineC2.fieldH z 0 x = H x) :
  let FG : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let FH : ℝ → ℝ := fun t => -(G t ^ 2 - G t ^ 2 * H t +
    3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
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
  (∀ y ∈ Ici (Y : ℝ),
    (IntegrableOn (fun t => KG y t * FG t) (Ici y) ∧
      G y = (n : ℝ) * A * (∫ s in Ioi (0 : ℝ), Real.cosh s *
        Real.exp (-(Real.sqrt 2 * ((R : ℝ) + y)) * Real.cosh s)) +
        ∫ t in Ici y, KG y t * FG t) ∧
    (IntegrableOn (fun t => KH y t * FH t) (Ici y) ∧
      H y = B * (∫ s in Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + y)) * Real.cosh s)) +
        ∫ t in Ici y, KH y t * FH t)) → ExteriorVolterraRelation n hn R A B z z := by
  intro FG FH KG KH hrep y
  obtain ⟨⟨hiG, hvG⟩, ⟨hiH, hvH⟩⟩ := hrep y y.property
  have heG (s : Ici (Y : ℝ)) :
      (n : ℝ) / ((R : ℝ) + (y : ℝ)) * exteriorMagneticIntegrand n hn R z y s =
        if (y : ℝ) ≤ (s : ℝ) then KG y s * FG s else 0 := by
    rw [exterior_magnetic_integrand_normalized, exterior_normalized_magnetic_kernel_literal]
    simp only [KG, FG, ← (hz s).1, ← (hz s).2]
  have heH (s : Ici (Y : ℝ)) :
      (-1 : ℝ) * exteriorScalarIntegrand n hn R z y s =
        if (y : ℝ) ≤ (s : ℝ) then KH y s * FH s else 0 := by
    rw [exterior_scalar_integrand_normalized, exterior_scalar_kernel_literal]
    simp only [KH, FH, ← (hz s).1, ← (hz s).2]
    split_ifs <;> ring
  have hc : (n : ℝ) / ((R : ℝ) + (y : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (add_pos R.property (Y.property.trans_le y.property)).ne'
  obtain ⟨hiRawG, hvRawG⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
    (exteriorMagneticIntegrand n hn R z y) (fun t => KG y t * FG t) hc heG hiG
  obtain ⟨hiRawH, hvRawH⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
    (exteriorScalarIntegrand n hn R z y) (fun t => KH y t * FH t)
    (by norm_num : (-1 : ℝ) ≠ 0) heH hiH
  have hypos := add_pos R.property (Y.property.trans_le y.property)
  refine ⟨hiRawG, hiRawH, ?_, ?_⟩
  · apply mul_left_cancel₀ hc
    rw [exteriorMagneticRaw_normalized, (hz y).1, mul_add, hvRawG,
      ModifiedBessel.exteriorMagneticDecay_eq_literal]
    have halg (u f : ℝ) (hu : u ≠ 0) : (n : ℝ) / u * (A * (u * f)) = (n : ℝ) * A * f := by
      field_simp
    dsimp only [exteriorRadialCoordinate, exteriorMagneticRate, ContinuousMap.coe_mk]
    rw [halg _ _ hypos.ne']
    exact hvG
  · rw [neg_one_mul] at hvRawH
    rw [(hz y).2, ModifiedBessel.exteriorScalarDecay_eq_literal, sub_eq_add_neg, hvRawH]
    exact hvH

/-- Actual finite-norm classical exterior fields obey the literal Volterra
relation with their prescribed raw Wronskian limits. All forcing convergence,
regularity and vanishing growing-coordinate inputs are produced internally. -/
theorem exteriorEquations_volterraRelation {ρ : ℝ} (hρ : 0 < ρ)
    (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hR : 1 ≤ (R : ℝ)) (hmR : 1 ≤ Real.sqrt 2 * (R : ℝ))
    (hμR : 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ))
    (n : ℕ) (hn : 0 < n) (A B : ℝ) (z : ExteriorC2Space β Y)
    (heq : ExteriorEquations R z) (hcoeff : ExteriorBesselCoefficients n hn R A B z) :
    ExteriorVolterraRelation n hn R A B z z := by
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
  let G1 := HalfLineC1.extend (PairedHalfLineC2.fieldG z 1)
  let H1 := HalfLineC1.extend (PairedHalfLineC2.fieldH z 1)
  have hdG (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :
      HasDerivWithinAt G (G1 x) (Ici (Y : ℝ)) x := by
    rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldG z 1) ⟨x, hx⟩]
    exact PairedHalfLineC2.hasDerivWithinAt_fieldG z 0 ⟨x, hx⟩
  have hdH (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :
      HasDerivWithinAt H (H1 x) (Ici (Y : ℝ)) x := by
    rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldH z 1) ⟨x, hx⟩]
    exact PairedHalfLineC2.hasDerivWithinAt_fieldH z 0 ⟨x, hx⟩
  have hddG (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :
      HasDerivWithinAt G1 ((-1 / ((R : ℝ) + x)) * G1 x +
        (2 + 1 / ((R : ℝ) + x) ^ 2) * G x + FG x) (Ici (Y : ℝ)) x := by
    apply (PairedHalfLineC2.hasDerivWithinAt_fieldG z 1 ⟨x, hx⟩).congr_deriv
    dsimp only [G1, G, H, FG]
    rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldG z 1) ⟨x, hx⟩,
      HalfLineC1.extend_coe (PairedHalfLineC2.fieldG z 0) ⟨x, hx⟩,
      HalfLineC1.extend_coe (PairedHalfLineC2.fieldH z 0) ⟨x, hx⟩]
    have he := (heq ⟨x, hx⟩).1
    dsimp only at he
    change PairedHalfLineC2.fieldG z 2 ⟨x, hx⟩ = _
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have hddH (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :
      HasDerivWithinAt H1 ((-1 / ((R : ℝ) + x)) * H1 x +
        (2 * (β : ℝ)) * H x + FH x) (Ici (Y : ℝ)) x := by
    apply (PairedHalfLineC2.hasDerivWithinAt_fieldH z 1 ⟨x, hx⟩).congr_deriv
    dsimp only [H1, G, H, FH]
    rw [HalfLineC1.extend_coe (PairedHalfLineC2.fieldH z 1) ⟨x, hx⟩,
      HalfLineC1.extend_coe (PairedHalfLineC2.fieldG z 0) ⟨x, hx⟩,
      HalfLineC1.extend_coe (PairedHalfLineC2.fieldH z 0) ⟨x, hx⟩]
    have he := (heq ⟨x, hx⟩).2
    dsimp only at he
    change PairedHalfLineC2.fieldH z 2 ⟨x, hx⟩ = _
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  apply exterior_relation_of_terminal_pair β R Y n hn A B z G H
    (fun x => ⟨(HalfLineC1.extend_coe _ x).symm, (HalfLineC1.extend_coe _ x).symm⟩)
  apply exterior_terminal_pair (M := ‖z‖) hρ β R Y hR hmR hμR n A B G H G1 H1 FG FH
    hAG hAH hcG hcH hb hdG hdH hddG hddH
  · intro x hx
    have h0 := exterior_carrier_jets_bounded β Y z 0 x hx
    have h1 := exterior_carrier_jets_bounded β Y z 1 x hx
    exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩
  · have ht : Tendsto (fun x : Ici (Y : ℝ) =>
        (n : ℝ) * exteriorMagneticWronskianCoefficient n hn R z x) atTop (𝓝 ((n : ℝ) * A)) :=
      hcoeff.1.const_mul (n : ℝ)
    simpa only [G, G1, HalfLineC1.extend_coe,
      ModifiedBessel.exterior_magnetic_coefficient_normalized] using ht
  · have ht : Tendsto (fun x : Ici (Y : ℝ) =>
        exteriorScalarWronskianCoefficient R z x) atTop (𝓝 B) := hcoeff.2
    simpa only [H, H1, HalfLineC1.extend_coe,
      ModifiedBessel.exterior_scalar_coefficient_normalized] using ht

end GiantVortex
end
