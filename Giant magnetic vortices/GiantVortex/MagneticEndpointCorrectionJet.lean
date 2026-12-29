module

public import GiantVortex.MagneticEndpointCorrectionCalculus
public import GiantVortex.MagneticEndpointCorrectionBounds
import Mathlib.Tactic.Linarith

/-! The magnetic endpoint correction as a literal intrinsic interval jet. -/

noncomputable section
public section
open Set
namespace GiantVortex.MagneticEndpointCorrection

/-- The explicit homogeneous correction with prescribed value and inward derivative at `T`. -/
@[expose] def jet {K T R : ℝ} (hTR : T < R) (α γ : ℝ) : IntervalC1.Jet K T :=
  let A := (α / (R - T) - γ) / 2
  let B := ((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2
  IntervalC1.ofFunctions (fun x => A * (R - x) + B / (R - x))
    (fun x => -A + B / (R - x) ^ (2 : ℕ))
    (fun _x hx => (profile_hasDerivAt (A := A) (B := B)
      (ne_of_gt (sub_pos.mpr (hx.2.trans_lt hTR)))).continuousAt.continuousWithinAt)
    (fun _x hx => (profileJet_hasDerivAt (A := A) (B := B)
      (ne_of_gt (sub_pos.mpr (hx.2.trans_lt hTR)))).continuousAt.continuousWithinAt)
    (fun _x hx => (profile_hasDerivAt (A := A) (B := B)
      (ne_of_gt (sub_pos.mpr (hx.2.trans_lt hTR)))).hasDerivWithinAt)

theorem jet_values {K T R : ℝ} (hTR : T < R) (α γ : ℝ) (x : Icc K T) :
    IntervalC1.value (jet hTR α γ) x =
      ((α / (R - T) - γ) / 2) * (R - x) +
        (((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2) / (R - x) ∧
    IntervalC1.velocity (jet hTR α γ) x =
      -((α / (R - T) - γ) / 2) +
        (((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2) / (R - x) ^ (2 : ℕ) := by
  exact ⟨rfl, rfl⟩

theorem jet_endpoint {K T R : ℝ} (hKT : K ≤ T) (hTR : T < R) (α γ : ℝ) :
    IntervalC1.value (jet hTR α γ) ⟨T, hKT, le_rfl⟩ = α ∧
      IntervalC1.velocity (jet hTR α γ) ⟨T, hKT, le_rfl⟩ = γ := by
  exact endpoint_values (sub_pos.mpr hTR).ne'

theorem jet_velocity_equation {K T R : ℝ} (hTR : T < R) (α γ : ℝ)
    (x : Icc K T) :
    HasDerivWithinAt
      (fun y => -((α / (R - T) - γ) / 2) +
        (((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2) / (R - y) ^ (2 : ℕ))
      (IntervalC1.velocity (jet hTR α γ) x / (R - x) +
        IntervalC1.value (jet hTR α γ) x / (R - x) ^ (2 : ℕ))
      (Icc K T) (x : ℝ) := by
  apply (profileJet_hasDerivAt (A := (α / (R - T) - γ) / 2)
    (B := ((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2)
    (ne_of_gt (sub_pos.mpr (x.property.2.trans_lt hTR)))).hasDerivWithinAt.congr_deriv
  exact homogeneous_equation (ne_of_gt (sub_pos.mpr (x.property.2.trans_lt hTR)))

theorem jet_norm_bound {K T R c p : ℝ} (hTR : T < R)
    (hK : 1 ≤ K) (hKT : K < T) (hhalf : 2 * T ≤ R)
    (hR : 1 ≤ R) (hc : 0 ≤ c) (hp : 0 ≤ p) (α γ : ℝ) :
    IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c p (jet hTR α γ) ≤
      6 * R * (1 + T) * Real.exp (c * T ^ (2 : ℕ)) *
        (|α| + |γ| / (1 + T)) := by
  exact endpoint_jetNorm_bound hK hKT hhalf hR hc hp (jet hTR α γ)
    (fun x => (jet_values hTR α γ x).1) (fun x => (jet_values hTR α γ x).2)

end GiantVortex.MagneticEndpointCorrection
end
