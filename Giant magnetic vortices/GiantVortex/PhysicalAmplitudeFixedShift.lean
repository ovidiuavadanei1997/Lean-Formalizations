module

public import GiantVortex.PhysicalAmplitudeVolterraError
public import GiantVortex.BesselShiftedValueComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-shift comparison of both renormalized amplitudes with weighted
values. The exponential error is uniform in the cutoff and radius. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialExterior

private theorem fixed_shift_bound {ρ q : ℝ} (R Y : Ioi (0 : ℝ)) (hρ : 0 < ρ)
    (hq : ρ ≤ q) (hlarge : 2 ≤ ρ * (R : ℝ)) (ν : Fin 2) (a v : ℝ) :
    let f := Real.sqrt (2 * q * (R : ℝ) / Real.pi) * Real.exp (q * (R : ℝ)) *
      ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val *
        Real.exp (-(q * ((R : ℝ) + (Y : ℝ))) * Real.cosh t)
    |a - Real.exp (q * (Y : ℝ)) * v| ≤
      |Real.exp (q * (Y : ℝ)) * (v - a * f)| + |a| * ((2 / ρ + (Y : ℝ)) / (R : ℝ)) := by
  intro f
  have hx := hlarge.trans (mul_le_mul hq (le_add_of_nonneg_right Y.property.le)
    R.property.le (hρ.trans_le hq).le)
  have he : |Real.exp (q * (Y : ℝ)) * f - 1| ≤ (2 / ρ + (Y : ℝ)) / (R : ℝ) :=
    (ModifiedBessel.shifted_value_comparison (hρ.trans_le hq) R.property Y.property.le hx ν).trans
      ((div_le_div_of_nonneg_right (add_le_add
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hρ hq) le_rfl)
          (add_nonneg R.property.le Y.property.le)).trans
        (div_le_div_of_nonneg_left (add_nonneg (by positivity : 0 ≤ 2 / ρ) Y.property.le)
          R.property (le_add_of_nonneg_right Y.property.le)))
  rw [show a - Real.exp (q * (Y : ℝ)) * v =
    -(Real.exp (q * (Y : ℝ)) * (v - a * f)) - a * (Real.exp (q * (Y : ℝ)) * f - 1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul a]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (abs_nonneg _))

/-- The two fixed-Y inequalities, with one constant for the nonlinear
tail and explicit dependence on Y in the radial correction. -/
theorem exists_uniform_fixed_shift_amplitude_error (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 2 ≤ ρ * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ a b : ℝ, ∀ z : ExteriorC2Space β Y,
        ExteriorVolterraRelation n hn R (exteriorMagneticCoefficient n hn R a)
          (exteriorScalarCoefficient β R b) z z →
        ∀ D P : ℝ, ‖z‖ ≤ D → |a| + |b| ≤ P →
        |a - Real.exp (Real.sqrt 2 * (Y : ℝ)) * PairedHalfLineC2.fieldG z 0 ⟨Y, le_rfl⟩| +
        |b - Real.exp (Real.sqrt (2 * (β : ℝ)) * (Y : ℝ)) *
          PairedHalfLineC2.fieldH z 0 ⟨Y, le_rfl⟩| ≤
          C * (17 * D ^ 2 + 7 * D ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) +
          P * (2 / ρ + (Y : ℝ)) / (R : ℝ) := by
  obtain ⟨C, hC, hvol⟩ := exists_uniform_physical_amplitude_volterra_error ρ hρ
  refine ⟨C, hC, ?_⟩
  intro β R Y hgap hR hx n hn a b z hrel D P hz hab
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hgap
  have hm : ρ ≤ Real.sqrt 2 := by linarith
  have hμ : ρ ≤ Real.sqrt (2 * (β : ℝ)) := by linarith
  have hq (q : ℝ) (h : ρ ≤ q) : 1 ≤ q * (R : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (hx.trans (mul_le_mul_of_nonneg_right h R.property.le))
  have hg := hvol β R Y hgap hR (hq _ hm) (hq _ hμ) n hn a b z hrel
  have hG := fixed_shift_bound R Y hρ hm hx 1 a (PairedHalfLineC2.fieldG z 0 ⟨Y, le_rfl⟩)
  have hH := fixed_shift_bound R Y hρ hμ hx 0 b (PairedHalfLineC2.fieldH z 0 ⟨Y, le_rfl⟩)
  refine (add_le_add hG hH).trans ?_
  rw [add_add_add_comm, ← add_mul, mul_div_assoc P]
  refine add_le_add (hg.trans ?_) (mul_le_mul_of_nonneg_right hab
    (div_nonneg (add_nonneg (by positivity : 0 ≤ 2 / ρ) Y.property.le) R.property.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 3) (by norm_num))) hC.le)
    (Real.exp_pos _).le

end GiantVortex.RadialExterior
end
