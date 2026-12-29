module

public import GiantVortex.ExteriorBesselGreenJets
public import GiantVortex.ExteriorBesselGreenIdentification
public import GiantVortex.ExteriorBesselPolynomialDifferences
public import GiantVortex.ExteriorVolterraOutputUniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual nonlinear Green output on the complete exterior C² space. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- The nonlinear part of the literal Volterra map exists for every input in
the source carrier and has a uniform quadratic-cubic weighted estimate. -/
theorem exists_uniform_nonlinear_green_response (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ z : ExteriorC2Space β Y,
      ∃ w : ExteriorC2Space β Y,
        ‖w‖ ≤ C * (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
        ExteriorVolterraRelation n hn R 0 0 z w ∧
        ∀ y : Ici (Y : ℝ),
          (PairedHalfLineC2.fieldG w 2 y + PairedHalfLineC2.fieldG w 1 y / ((R : ℝ) + y) -
            (2 + 1 / ((R : ℝ) + y) ^ 2) * PairedHalfLineC2.fieldG w 0 y =
              -4 * PairedHalfLineC2.fieldG z 0 y * PairedHalfLineC2.fieldH z 0 y +
                2 * PairedHalfLineC2.fieldG z 0 y * (PairedHalfLineC2.fieldH z 0 y) ^ 2) ∧
          (PairedHalfLineC2.fieldH w 2 y + PairedHalfLineC2.fieldH w 1 y / ((R : ℝ) + y) -
            2 * (β : ℝ) * PairedHalfLineC2.fieldH w 0 y =
              -((PairedHalfLineC2.fieldG z 0 y) ^ 2 -
                (PairedHalfLineC2.fieldG z 0 y) ^ 2 * PairedHalfLineC2.fieldH z 0 y +
                3 * (β : ℝ) * (PairedHalfLineC2.fieldH z 0 y) ^ 2 -
                (β : ℝ) * (PairedHalfLineC2.fieldH z 0 y) ^ 3)) := by
  obtain ⟨C, hC, hgreen⟩ := ModifiedBessel.exists_uniform_exterior_green_pair ρ hρ
  refine ⟨C, hC, ?_⟩
  intro β R Y hgap hR hmR hμR n hn z
  have hμ := hgap.trans_le (min_le_left _ _)
  have hmμ := hgap.trans_le (min_le_right _ _)
  have hρm : ρ ≤ Real.sqrt 2 := by linarith only [hμ, hmμ, hρ]
  have hρμ : ρ ≤ Real.sqrt (2 * (β : ℝ)) := by linarith only [hμ, hρ]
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
  obtain ⟨w, hwn, hww⟩ := hgreen β R Y hρm hρμ hR hmR hμR AG AH hAG hAH
    FG FH hcG hcH (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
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
  refine ⟨w, ?_, ?_, ?_⟩
  · have he : Real.exp (-ρ * (Y : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) Y.property.le)
    calc
      ‖w‖ ≤ C * (AG + AH) * Real.exp (-ρ * (Y : ℝ)) := hwn
      _ ≤ C * (AG + AH) := mul_le_of_le_one_right
        (mul_nonneg hC.le (add_nonneg hAG hAH)) he
      _ = _ := by dsimp only [AG, AH]; ring
  · intro y
    obtain ⟨hiG, hiH, hvG, hvH, _⟩ := hww y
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
    obtain ⟨hiRawG, hvRawG⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
      (exteriorMagneticIntegrand n hn R z y) (fun t => KG y t * FG t) hc heG hiG
    obtain ⟨hiRawH, hvRawH⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
      (exteriorScalarIntegrand n hn R z y) (fun t => KH y t * FH t)
      (by norm_num : (-1 : ℝ) ≠ 0) heH hiH
    refine ⟨hiRawG, hiRawH, ?_, ?_⟩
    · simp only [zero_mul, zero_add]
      apply mul_left_cancel₀ hc
      rw [← hvRawG] at hvG
      rw [← hvG]
      dsimp only [exteriorMagneticRaw, ContinuousMap.coe_mk]
      field_simp [hn.ne', (add_pos R.property (Y.property.trans_le y.property)).ne']
    · simp only [zero_mul, zero_sub]
      rw [hvH, ← hvRawH, neg_one_mul]

  · intro y
    simpa only [FG, FH, G, H, HalfLineC1.extend_coe] using (hww y).2.2.2.2

/-- Any two outputs of the actual Volterra relation with equal prescribed
amplitudes satisfy the manuscript's common-ball difference estimate. -/
theorem exists_uniform_volterra_difference_bound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ r A B : ℝ,
      ∀ z v wz wv : ExteriorC2Space β Y,
      z ∈ Metric.closedBall 0 r → v ∈ Metric.closedBall 0 r →
      ExteriorVolterraRelation n hn R A B z wz →
      ExteriorVolterraRelation n hn R A B v wv →
      ‖wz - wv‖ ≤ C * (34 * r + 21 * r ^ 2) * Real.exp (-(3 * ρ) * (Y : ℝ)) * ‖z - v‖ := by
  obtain ⟨C, hC, hgreen⟩ := ModifiedBessel.exists_uniform_exterior_green_pair ρ hρ
  refine ⟨C, hC, ?_⟩
  intro β R Y hgap hR hmR hμR n hn r A B z v wz wv hz hv hTz hTv
  have hr : 0 ≤ r := (norm_nonneg z).trans (mem_closedBall_zero_iff.mp hz)
  have hμ := hgap.trans_le (min_le_left _ _)
  have hmμ := hgap.trans_le (min_le_right _ _)
  have hρm : ρ ≤ Real.sqrt 2 := by linarith only [hμ, hmμ, hρ]
  have hρμ : ρ ≤ Real.sqrt (2 * (β : ℝ)) := by linarith only [hμ, hρ]
  let G := HalfLineC1.extend (PairedHalfLineC2.fieldG z 0)
  let H := HalfLineC1.extend (PairedHalfLineC2.fieldH z 0)
  let U := HalfLineC1.extend (PairedHalfLineC2.fieldG v 0)
  let V := HalfLineC1.extend (PairedHalfLineC2.fieldH v 0)
  let FG : ℝ → ℝ := fun t => (-4 * G t * H t + 2 * G t * H t ^ 2) -
    (-4 * U t * V t + 2 * U t * V t ^ 2)
  let FH : ℝ → ℝ := fun t => -((G t ^ 2 - G t ^ 2 * H t +
    3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3) -
      (U t ^ 2 - U t ^ 2 * V t + 3 * (β : ℝ) * V t ^ 2 - (β : ℝ) * V t ^ 3))
  let AG := (8 * r + 6 * r ^ 2) * ‖z - v‖ * Real.exp (-(3 * ρ) * (Y : ℝ))
  let AH := (26 * r + 15 * r ^ 2) * ‖z - v‖ * Real.exp (-(3 * ρ) * (Y : ℝ))
  have hAG : 0 ≤ AG := by positivity
  have hAH : 0 ≤ AH := by positivity
  have cMag (P Q : C(ℝ, ℝ)) :
      Continuous (fun t => -4 * P t * Q t + 2 * P t * Q t ^ 2) :=
    ((continuous_const.mul P.continuous).mul Q.continuous).add
      ((continuous_const.mul P.continuous).mul (Q.continuous.pow 2))
  have cScal (P Q : C(ℝ, ℝ)) : Continuous (fun t =>
      P t ^ 2 - P t ^ 2 * Q t + 3 * (β : ℝ) * Q t ^ 2 - (β : ℝ) * Q t ^ 3) :=
    (((P.continuous.pow 2).sub ((P.continuous.pow 2).mul Q.continuous)).add
      (continuous_const.mul (Q.continuous.pow 2))).sub
        (continuous_const.mul (Q.continuous.pow 3))
  have hcG : ContinuousOn FG (Ici (Y : ℝ)) := ((cMag G H).sub (cMag U V)).continuousOn
  have hcH : ContinuousOn FH (Ici (Y : ℝ)) := ((cScal G H).sub (cScal U V)).neg.continuousOn
  have hb (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) :
      |FG t| ≤ AG * Real.exp (-(Real.sqrt 2 + ρ) * t) ∧
      |FH t| ≤ AH * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t) := by
    obtain ⟨hbG, hbH⟩ := ExteriorPolynomial.source_difference_bounds β Y z v hz hv hρ hgap ⟨t, ht⟩
    have hGt : G t = PairedHalfLineC2.fieldG z 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    have hHt : H t = PairedHalfLineC2.fieldH z 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    have hUt : U t = PairedHalfLineC2.fieldG v 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    have hVt : V t = PairedHalfLineC2.fieldH v 0 ⟨t, ht⟩ := HalfLineC1.extend_coe _ ⟨t, ht⟩
    constructor
    · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos ((Real.sqrt 2 + ρ) * t))).mpr
      rw [mul_comm |FG t|]
      simpa only [FG, AG, hGt, hHt, hUt, hVt] using hbG
    · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos ((Real.sqrt (2 * (β : ℝ)) + ρ) * t))).mpr
      rw [mul_comm |FH t|]
      simpa only [FH, AH, hGt, hHt, hUt, hVt, abs_neg] using hbH
  obtain ⟨w, hwn, hww⟩ := hgreen β R Y hρm hρμ hR hmR hμR AG AH hAG hAH
    FG FH hcG hcH (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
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
  have hw_eq : wz - wv = w := by
    apply exteriorC2Space_ext
    · intro y
      obtain ⟨hiG, _, hvG, _⟩ := hww y
      have heG (s : Ici (Y : ℝ)) :
          (n : ℝ) / ((R : ℝ) + (y : ℝ)) *
            (exteriorMagneticIntegrand n hn R z y s - exteriorMagneticIntegrand n hn R v y s) =
          if (y : ℝ) ≤ (s : ℝ) then KG y s * FG s else 0 := by
        rw [mul_sub, exterior_magnetic_integrand_normalized,
          exterior_magnetic_integrand_normalized, exterior_normalized_magnetic_kernel_literal]
        simp only [KG, FG, G, H, U, V, HalfLineC1.extend_coe]
        split_ifs <;> ring
      have hc : (n : ℝ) / ((R : ℝ) + (y : ℝ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
          (add_pos R.property (Y.property.trans_le y.property)).ne'
      obtain ⟨_, hInt⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
        (fun s => exteriorMagneticIntegrand n hn R z y s - exteriorMagneticIntegrand n hn R v y s)
        (fun t => KG y t * FG t) hc heG hiG
      rw [integral_sub (hTz y).1 (hTv y).1] at hInt
      rw [(exterior_fields_sub wz wv 0 y).1,
        ← exteriorMagneticRaw_normalized n hn R wz y,
        ← exteriorMagneticRaw_normalized n hn R wv y, ← mul_sub,
        (hTz y).2.2.1, (hTv y).2.2.1, add_sub_add_left_eq_sub]
      exact hInt.trans hvG.symm
    · intro y
      obtain ⟨_, hiH, _, hvH, _⟩ := hww y
      have heH (s : Ici (Y : ℝ)) :
          (-1 : ℝ) *
            (exteriorScalarIntegrand n hn R z y s - exteriorScalarIntegrand n hn R v y s) =
          if (y : ℝ) ≤ (s : ℝ) then KH y s * FH s else 0 := by
        rw [exterior_scalar_integrand_normalized, exterior_scalar_integrand_normalized,
          exterior_scalar_kernel_literal]
        simp only [KH, FH, G, H, U, V, HalfLineC1.extend_coe]
        split_ifs <;> ring
      obtain ⟨_, hInt⟩ := integrable_integral_of_normalized_forward (Y : ℝ) y
        (fun s => exteriorScalarIntegrand n hn R z y s - exteriorScalarIntegrand n hn R v y s)
        (fun t => KH y t * FH t) (by norm_num : (-1 : ℝ) ≠ 0) heH hiH
      rw [integral_sub (hTz y).2.1 (hTv y).2.1] at hInt
      rw [(exterior_fields_sub wz wv 0 y).2, (hTz y).2.2.2, (hTv y).2.2.2]
      calc
        _ = (-1 : ℝ) * ((∫ s, exteriorScalarIntegrand n hn R z y s
          ∂Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) -
          ∫ s, exteriorScalarIntegrand n hn R v y s
          ∂Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) := by ring
        _ = _ := hInt.trans hvH.symm
  rw [hw_eq]
  have he : Real.exp (-ρ * (Y : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) Y.property.le)
  calc
    ‖w‖ ≤ C * (AG + AH) * Real.exp (-ρ * (Y : ℝ)) := hwn
    _ ≤ C * (AG + AH) := mul_le_of_le_one_right
      (mul_nonneg hC.le (add_nonneg hAG hAH)) he
    _ = _ := by dsimp only [AG, AH]; ring

end GiantVortex
end
