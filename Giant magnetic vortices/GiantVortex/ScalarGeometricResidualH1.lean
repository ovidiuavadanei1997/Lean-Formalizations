module

public import GiantVortex.GeometricResidualH1
public import GiantVortex.EuclideanPairCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal geometric residual in the full H¹ carrier, from actual scalar jets. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_geometric_residual_h1 {L R C : ℝ} {φ Γ : ℝ → ℝ}
    (hL : 0 < L) (hR : 2 ≤ R) (hRL : 2 * L ≤ R) (hC : 0 ≤ C)
    (hφ : ∀ y ∈ Icc (-L) L, ContDiffAt ℝ 2 φ y)
    (hΓ : ∀ y ∈ Icc (-L) L, ContDiffAt ℝ 2 Γ y)
    (hb : ∀ y ∈ Icc (-L) L,
      |φ y| ≤ C ∧ |Γ y| ≤ C ∧ |deriv φ y| ≤ C ∧ |deriv Γ y| ≤ C ∧
        |deriv (deriv φ) y| ≤ C ∧ |deriv (deriv Γ) y| ≤ C) :
    ∃ r : IntervalH1 E (-L) L,
      IntervalH1Analysis.component 0 r =ᵐ[volume.restrict (Icc (-L) L)]
        (fun y => WithLp.toLp 2 ![-(R + y)⁻¹ * deriv φ y,
          -(R + y)⁻¹ * deriv Γ y + ((R + y)⁻¹) ^ 2 * Γ y]) ∧
      IntervalH1Analysis.component 1 r =ᵐ[volume.restrict (Icc (-L) L)]
        (fun y => WithLp.toLp 2 ![((R + y)⁻¹) ^ 2 * deriv φ y - (R + y)⁻¹ * deriv (deriv φ) y,
          -(R + y)⁻¹ * deriv (deriv Γ) y + 2 * ((R + y)⁻¹) ^ 2 * deriv Γ y -
            2 * ((R + y)⁻¹) ^ 3 * Γ y]) ∧
      ‖r‖ ≤ 40 * Real.sqrt (2 * L) * C / R := by
  let u : ℝ → E := fun y => WithLp.toLp 2 ![φ y, Γ y]
  let v : ℝ → E := fun y => WithLp.toLp 2 ![deriv φ y, deriv Γ y]
  let w : ℝ → E := fun y => WithLp.toLp 2 ![deriv (deriv φ) y, deriv (deriv Γ) y]
  have hu : ContDiffOn ℝ 1 u (Icc (-L) L) := fun y hy =>
    (EuclideanPair.contDiffAt_pair ((hφ y hy).of_le (by norm_num))
      ((hΓ y hy).of_le (by norm_num))).contDiffWithinAt
  have hφd : ∀ y ∈ Icc (-L) L, ContDiffAt ℝ 1 (deriv φ) y :=
    fun y hy => (hφ y hy).derivWithin (by norm_num)
  have hΓd : ∀ y ∈ Icc (-L) L, ContDiffAt ℝ 1 (deriv Γ) y :=
    fun y hy => (hΓ y hy).derivWithin (by norm_num)
  have hv : ContDiffOn ℝ 1 v (Icc (-L) L) := fun y hy =>
    (EuclideanPair.contDiffAt_pair (hφd y hy) (hΓd y hy)).contDiffWithinAt
  have hw : ContinuousOn w (Icc (-L) L) := fun y hy =>
    (EuclideanPair.contDiffAt_pair
      ((hφd y hy).derivWithin (m := 0) (by norm_num))
      ((hΓd y hy).derivWithin (m := 0) (by norm_num))).continuousAt.continuousWithinAt
  have hdu : ∀ y ∈ Icc (-L) L, HasDerivAt u (v y) y := fun y hy =>
    EuclideanPair.hasDerivAt_pair ((hφ y hy).differentiableAt (by norm_num)).hasDerivAt
      ((hΓ y hy).differentiableAt (by norm_num)).hasDerivAt
  have hdv : ∀ y ∈ Icc (-L) L, HasDerivAt v (w y) y := fun y hy =>
    EuclideanPair.hasDerivAt_pair ((hφd y hy).differentiableAt (by norm_num)).hasDerivAt
      ((hΓd y hy).differentiableAt (by norm_num)).hasDerivAt
  have hum : ∀ y ∈ Icc (-L) L, ‖u y‖ ≤ 2 * C := fun y hy =>
    EuclideanPair.norm_pair_le (hb y hy).1 (hb y hy).2.1
  have hvm : ∀ y ∈ Icc (-L) L, ‖v y‖ ≤ 2 * C := fun y hy =>
    EuclideanPair.norm_pair_le (hb y hy).2.2.1 (hb y hy).2.2.2.1
  have hwm : ∀ y ∈ Icc (-L) L, ‖w y‖ ≤ 2 * C := fun y hy =>
    EuclideanPair.norm_pair_le (hb y hy).2.2.2.2.1 (hb y hy).2.2.2.2.2
  let r := GeometricResidualH1.toH1 hL hR hRL u v w hu hv hw hdu hdv
  have hr := GeometricResidualH1.coeFn_toH1_value hL hR hRL u v w hu hv hw hdu hdv
  have hr' := GeometricResidualH1.coeFn_toH1_derivative hL hR hRL u v w hu hv hw hdu hdv
  have hn := GeometricResidualH1.norm_toH1_le hL hR hRL u v w hu hv hw hdu hdv
    (by positivity : 0 ≤ 2 * C) hum hvm hwm
  exact ⟨r, hr, hr', hn.trans_eq (by ring)⟩

end GiantVortex.RadialCore
end
