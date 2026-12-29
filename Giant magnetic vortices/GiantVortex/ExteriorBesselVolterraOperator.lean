module

public import GiantVortex.ExteriorBesselGreenNonlinear
public import GiantVortex.ExteriorBesselLinearPair
public import GiantVortex.ExteriorEquations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Construction of the actual exterior Volterra output and global operator. -/

public section
open Set
namespace GiantVortex

/-- The homogeneous and nonlinear responses give the exact Volterra output,
with a common global estimate and the physical equations at a fixed point. -/
theorem exists_uniform_volterra_output (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ Ahat Bhat : ℝ, ∀ z : ExteriorC2Space β Y,
      ∃ w : ExteriorC2Space β Y,
        ExteriorVolterraRelation n hn R (exteriorMagneticCoefficient n hn R Ahat)
          (exteriorScalarCoefficient β R Bhat) z w ∧
        ‖w‖ ≤ C * (|Ahat| + |Bhat|) +
          C * (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
        (w = z → ExteriorEquations R z) := by
  obtain ⟨CL, hCL, hlinear⟩ := ModifiedBessel.exists_uniform_exterior_linear_pair
  obtain ⟨CG, hCG, hgreen⟩ := exists_uniform_nonlinear_green_response ρ hρ
  refine ⟨max CL CG, hCL.trans_le (le_max_left _ _), ?_⟩
  intro β R Y hgap hR hmR hμR n hn Ahat Bhat z
  obtain ⟨l, hln, hl⟩ := hlinear β n hn R Y hR hmR hμR Ahat Bhat
  obtain ⟨w, hwn, hw, hwe⟩ := hgreen β R Y hgap hR hmR hμR n hn z
  refine ⟨l + w, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨hiG, hiH, hwG, hwH⟩ := hw y
    obtain ⟨hlG, hlH, _⟩ := hl y
    refine ⟨hiG, hiH, ?_, ?_⟩
    · have hc : (n : ℝ) / ((R : ℝ) + (y : ℝ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
          (add_pos R.property (Y.property.trans_le y.property)).ne'
      apply mul_left_cancel₀ hc
      rw [exteriorMagneticRaw_normalized, (exterior_fields_add l w 0 y).1,
        hlG, ← exteriorMagneticRaw_normalized n hn R w y, hwG]
      simp only [zero_mul, zero_add, mul_add]
    · rw [(exterior_fields_add l w 0 y).2, hlH, hwH]
      simp only [zero_mul, sub_eq_add_neg]
      ring
  · have hpoly : 0 ≤ (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) _))) (Real.exp_pos _).le
    calc
      ‖l + w‖ ≤ ‖l‖ + ‖w‖ := norm_add_le _ _
      _ ≤ CL * (|Ahat| + |Bhat|) +
          CG * (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) :=
        add_le_add hln hwn
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right CL CG) hpoly)
  · intro heq y
    dsimp only
    have hlE := (hl y).2.2
    have hwE := hwe y
    have hG (j : Fin 3) : PairedHalfLineC2.fieldG z j y =
        PairedHalfLineC2.fieldG l j y + PairedHalfLineC2.fieldG w j y := by
      rw [← heq, (exterior_fields_add l w j y).1]
    have hH (j : Fin 3) : PairedHalfLineC2.fieldH z j y =
        PairedHalfLineC2.fieldH l j y + PairedHalfLineC2.fieldH w j y := by
      rw [← heq, (exterior_fields_add l w j y).2]
    constructor
    · change PairedHalfLineC2.fieldG z 2 y + PairedHalfLineC2.fieldG z 1 y / ((R : ℝ) + y) -
        (2 + 1 / ((R : ℝ) + y) ^ 2) * PairedHalfLineC2.fieldG z 0 y = _
      rw [hG 2, hG 1, hG 0]
      rw [hG 0] at hwE
      rw [add_div]
      linarith only [hlE.1, hwE.1]
    · change PairedHalfLineC2.fieldH z 2 y + PairedHalfLineC2.fieldH z 1 y / ((R : ℝ) + y) -
        2 * (β : ℝ) * PairedHalfLineC2.fieldH z 0 y = _
      rw [hH 2, hH 1, hH 0]
      rw [hH 0] at hwE
      rw [add_div]
      linarith only [hlE.2, hwE.2]

/-- The globally defined Volterra map is selected from its proved unique
output, with one constant for its size and every common-ball difference. -/
theorem exists_uniform_volterra_operator (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n,
      ∃ T : ℝ → ℝ → ExteriorC2Space β Y → ExteriorC2Space β Y,
        (∀ Ahat Bhat z, ExteriorVolterraRelation n hn R
          (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat)
          z (T Ahat Bhat z)) ∧
        (∀ Ahat Bhat z,
          ‖T Ahat Bhat z‖ ≤ C * (|Ahat| + |Bhat|) +
            C * (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
          (T Ahat Bhat z = z → ExteriorEquations R z)) ∧
        (∀ Ahat Bhat r z v, z ∈ Metric.closedBall 0 r → v ∈ Metric.closedBall 0 r →
          ‖T Ahat Bhat z - T Ahat Bhat v‖ ≤
            C * (34 * r + 21 * r ^ 2) * Real.exp (-(3 * ρ) * (Y : ℝ)) * ‖z - v‖) := by
  obtain ⟨CO, hCO, hout⟩ := exists_uniform_volterra_output ρ hρ
  obtain ⟨CD, hCD, hdiff⟩ := exists_uniform_volterra_difference_bound ρ hρ
  refine ⟨max CO CD, hCO.trans_le (le_max_left _ _), ?_⟩
  intro β R Y hgap hR hmR hμR n hn
  have hex (Ahat Bhat : ℝ) (z : ExteriorC2Space β Y) :
      ∃! w : ExteriorC2Space β Y, ExteriorVolterraRelation n hn R
        (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat) z w := by
    obtain ⟨w, hw, _⟩ := hout β R Y hgap hR hmR hμR n hn Ahat Bhat z
    exact ⟨w, hw, fun v hv => exteriorVolterraRelation_unique_output n hn R hv hw⟩
  let T : ℝ → ℝ → ExteriorC2Space β Y → ExteriorC2Space β Y :=
    fun Ahat Bhat z => (hex Ahat Bhat z).choose
  have hT (Ahat Bhat : ℝ) (z : ExteriorC2Space β Y) :
      ExteriorVolterraRelation n hn R (exteriorMagneticCoefficient n hn R Ahat)
        (exteriorScalarCoefficient β R Bhat) z (T Ahat Bhat z) :=
    (hex Ahat Bhat z).choose_spec.1
  refine ⟨T, hT, ?_, ?_⟩
  · intro Ahat Bhat z
    obtain ⟨w, hw, hwn, hwe⟩ := hout β R Y hgap hR hmR hμR n hn Ahat Bhat z
    have he : w = T Ahat Bhat z := exteriorVolterraRelation_unique_output n hn R hw (hT Ahat Bhat z)
    refine ⟨?_, fun hfix => hwe (he.trans hfix)⟩
    rw [← he]
    refine hwn.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left CO CD) (add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left CO CD)
        (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) _)))) (Real.exp_pos _).le
  · intro Ahat Bhat r z v hz hv
    have hr : 0 ≤ r := (norm_nonneg z).trans (mem_closedBall_zero_iff.mp hz)
    refine (hdiff β R Y hgap hR hmR hμR n hn r _ _ z v
      (T Ahat Bhat z) (T Ahat Bhat v) hz hv (hT Ahat Bhat z) (hT Ahat Bhat v)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right CO CD)
          (add_nonneg (mul_nonneg (by norm_num) hr) (mul_nonneg (by norm_num) (sq_nonneg _))))
        (Real.exp_pos _).le) (norm_nonneg _)

end GiantVortex
end
