module

public import GiantVortex.ExteriorBesselLinearPair
public import GiantVortex.ExteriorBesselGreenIdentification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Weighted realization from actual terminal formulas. This step assumes no
weighted membership of the functions being represented. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- Genuine terminal formulas and improved source bounds produce a sharp
weighted paired C² representative. The constant precedes all radial parameters. -/
theorem exists_uniform_exterior_realization_from_terminal (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      ρ ≤ Real.sqrt 2 → ρ ≤ Real.sqrt (2 * (β : ℝ)) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ Ahat Bhat AG AH : ℝ, 0 ≤ AG → 0 ≤ AH →
      ∀ FG FH G H : ℝ → ℝ,
      ContinuousOn FG (Ici (Y : ℝ)) → ContinuousOn FH (Ici (Y : ℝ)) →
      (∀ t ∈ Ici (Y : ℝ), |FG t| ≤ AG * Real.exp (-(Real.sqrt 2 + ρ) * t)) →
      (∀ t ∈ Ici (Y : ℝ), |FH t| ≤ AH * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t)) →
      let fG : ℝ → ℝ := fun x => ∫ t in Ioi (0 : ℝ), Real.cosh t *
        Real.exp (-(Real.sqrt 2 * ((R : ℝ) + x)) * Real.cosh t)
      let fH : ℝ → ℝ := fun x => ∫ t in Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x)) * Real.cosh t)
      let gG : ℝ → ℝ := fun x => ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + x))
      let gH : ℝ → ℝ := fun x => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x))
      (∀ x ∈ Ici (Y : ℝ), G x = (n : ℝ) * exteriorMagneticCoefficient n hn R Ahat * fG x +
        ∫ t in Ici x, ((R : ℝ) + t) * (fG x * gG t - gG x * fG t) * FG t) →
      (∀ x ∈ Ici (Y : ℝ), H x = exteriorScalarCoefficient β R Bhat * fH x +
        ∫ t in Ici x, ((R : ℝ) + t) * (fH x * gH t - gH x * fH t) * FH t) →
      ∃ z : ExteriorC2Space β Y,
        ‖z‖ ≤ C * (|Ahat| + |Bhat| + AG + AH) ∧
        ∀ x : Ici (Y : ℝ),
          PairedHalfLineC2.fieldG z 0 x = G x ∧ PairedHalfLineC2.fieldH z 0 x = H x := by
  obtain ⟨CL, hCL, hlinear⟩ := ModifiedBessel.exists_uniform_exterior_linear_pair
  obtain ⟨CG, hCG, hgreen⟩ := ModifiedBessel.exists_uniform_exterior_green_pair ρ hρ
  refine ⟨CL + CG, add_pos hCL hCG, ?_⟩
  intro β R Y hρm hρμ hR hmR hμR n hn Ahat Bhat AG AH hAG hAH FG FH G H
    hcG hcH hbG hbH fG fH gG gH hrepG hrepH
  obtain ⟨l, hln, hl⟩ := hlinear β n hn R Y hR hmR hμR Ahat Bhat
  obtain ⟨w, hwn, hw⟩ := hgreen β R Y hρm hρμ hR hmR hμR AG AH hAG hAH
    FG FH hcG hcH hbG hbH
  refine ⟨l + w, ?_, ?_⟩
  · have he : Real.exp (-ρ * (Y : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) Y.property.le)
    have hwbound : ‖w‖ ≤ CG * (AG + AH) :=
      hwn.trans (mul_le_of_le_one_right (mul_nonneg hCG.le (add_nonneg hAG hAH)) he)
    have hAB : 0 ≤ |Ahat| + |Bhat| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      ‖l + w‖ ≤ ‖l‖ + ‖w‖ := norm_add_le l w
      _ ≤ CL * (|Ahat| + |Bhat|) + CG * (AG + AH) := add_le_add hln hwbound
      _ ≤ (CL + CG) * (|Ahat| + |Bhat| + AG + AH) := by
        nlinarith only [mul_nonneg hCL.le (add_nonneg hAG hAH), mul_nonneg hCG.le hAB]
  · intro x
    have hlG : PairedHalfLineC2.fieldG l 0 x =
        (n : ℝ) * exteriorMagneticCoefficient n hn R Ahat * fG x := by
      rw [(hl x).1, ModifiedBessel.exteriorMagneticDecay_eq_literal]
      change (n : ℝ) / ((R : ℝ) + (x : ℝ)) *
          (exteriorMagneticCoefficient n hn R Ahat * (((R : ℝ) + (x : ℝ)) * fG x)) = _
      have halg (u a f : ℝ) (hu : u ≠ 0) : (n : ℝ) / u * (a * (u * f)) = (n : ℝ) * a * f := by
        field_simp
      exact halg _ _ _ (add_pos R.property (Y.property.trans_le x.property)).ne'
    have hlH : PairedHalfLineC2.fieldH l 0 x = exteriorScalarCoefficient β R Bhat * fH x := by
      rw [(hl x).2.1, ModifiedBessel.exteriorScalarDecay_eq_literal]
      rfl
    constructor
    · rw [(exterior_fields_add l w 0 x).1, hlG, (hw x).2.2.1]
      exact (hrepG x x.property).symm
    · rw [(exterior_fields_add l w 0 x).2, hlH, (hw x).2.2.2.1]
      exact (hrepH x x.property).symm

end GiantVortex
end
