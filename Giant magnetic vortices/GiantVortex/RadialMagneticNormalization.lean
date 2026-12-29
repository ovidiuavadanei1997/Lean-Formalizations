module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Generic radial normalization and inverse normalization of actual first
and second within jets. No radial equation or vortex hypothesis is assumed. -/

public section
namespace GiantVortex.RadialMagneticNormalization

/-- Multiplication by the radius and division by a constant preserve the actual first jet. -/
theorem hasDerivWithinAt_inverse {s : Set ℝ} {n u : ℝ} {Γ Γ1 : ℝ → ℝ}
    (hΓ : HasDerivWithinAt Γ (Γ1 u) s u) :
    HasDerivWithinAt (fun t : ℝ => t * Γ t / n) ((Γ u + u * Γ1 u) / n) s u := by
  refine (((hasDerivWithinAt_id u s).fun_mul hΓ).div_const n).congr_deriv ?_
  simp only [id_eq, one_mul]

/-- The derivative of the actual inverse-normalized first-jet expression. -/
theorem hasDerivWithinAt_inverse_jet {s : Set ℝ} {n u : ℝ} {Γ Γ1 Γ2 : ℝ → ℝ}
    (hΓ : HasDerivWithinAt Γ (Γ1 u) s u)
    (hΓ1 : HasDerivWithinAt Γ1 (Γ2 u) s u) :
    HasDerivWithinAt (fun t : ℝ => (Γ t + t * Γ1 t) / n)
      ((2 * Γ1 u + u * Γ2 u) / n) s u := by
  refine ((hΓ.add ((hasDerivWithinAt_id u s).mul hΓ1)).div_const n).congr_deriv ?_
  simp only [id_eq, one_mul]
  ring

/-- The first inverse-normalized jet with an affine radius on a shifted ray. -/
theorem hasDerivWithinAt_inverse_shifted {s : Set ℝ} {n R u : ℝ} {Γ Γ1 : ℝ → ℝ}
    (hΓ : HasDerivWithinAt Γ (Γ1 u) s u) :
    HasDerivWithinAt (fun t : ℝ => (R + t) * Γ t / n)
      ((Γ u + (R + u) * Γ1 u) / n) s u := by
  refine ((((hasDerivWithinAt_id u s).const_add R).fun_mul hΓ).div_const n).congr_deriv ?_
  simp only [id_eq, one_mul]

/-- The derivative of the actual first-jet expression with an affine radius. -/
theorem hasDerivWithinAt_inverse_shifted_jet {s : Set ℝ} {n R u : ℝ}
    {Γ Γ1 Γ2 : ℝ → ℝ}
    (hΓ : HasDerivWithinAt Γ (Γ1 u) s u)
    (hΓ1 : HasDerivWithinAt Γ1 (Γ2 u) s u) :
    HasDerivWithinAt (fun t : ℝ => (Γ t + (R + t) * Γ1 t) / n)
      ((2 * Γ1 u + (R + u) * Γ2 u) / n) s u := by
  refine ((hΓ.add (((hasDerivWithinAt_id u s).const_add R).mul hΓ1)).div_const n).congr_deriv ?_
  simp only [id_eq, one_mul]
  ring

/-- Normalization by the radius converts the actual first jet at a positive point. -/
theorem hasDerivWithinAt_normalize {s : Set ℝ} {n u : ℝ} {a a1 : ℝ → ℝ}
    (hu : 0 < u) (ha : HasDerivWithinAt a (a1 u) s u) :
    HasDerivWithinAt (fun t : ℝ => n * a t / t)
      (n * a1 u / u - n * a u / u ^ 2) s u := by
  refine ((ha.const_mul n).fun_div (hasDerivWithinAt_id u s) hu.ne').congr_deriv ?_
  simp only [id_eq, mul_one]
  field_simp [hu.ne']

/-- The derivative of the actual normalized first-jet expression. -/
theorem hasDerivWithinAt_normalize_jet {s : Set ℝ} {n u : ℝ} {a a1 a2 : ℝ → ℝ}
    (hu : 0 < u) (ha : HasDerivWithinAt a (a1 u) s u)
    (ha1 : HasDerivWithinAt a1 (a2 u) s u) :
    HasDerivWithinAt (fun t : ℝ => n * a1 t / t - n * a t / t ^ 2)
      (n * a2 u / u - 2 * n * a1 u / u ^ 2 + 2 * n * a u / u ^ 3) s u := by
  refine (((ha1.const_mul n).fun_div (hasDerivWithinAt_id u s) hu.ne').sub
    ((ha.const_mul n).fun_div ((hasDerivWithinAt_id u s).pow 2)
      (pow_ne_zero 2 hu.ne'))).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, mul_one, Nat.cast_ofNat]
  field_simp [hu.ne']
  ring

theorem normalize_inverse {n u : ℝ} (hn : n ≠ 0) (hu : 0 < u) (Γ0 : ℝ) :
    n * (u * Γ0 / n) / u = Γ0 := by
  field_simp [hn, hu.ne']

theorem inverse_normalize {n u : ℝ} (hn : n ≠ 0) (hu : 0 < u) (a0 : ℝ) :
    u * (n * a0 / u) / n = a0 := by
  field_simp [hn, hu.ne']

/-- The radial second-order operator under the literal inverse normalization. -/
theorem inverse_radial_operator {n u : ℝ} (hn : n ≠ 0) (hu : 0 < u) (Γ0 Γ1 Γ2 : ℝ) :
    let a0 := u * Γ0 / n
    let a1 := (Γ0 + u * Γ1) / n
    let a2 := (2 * Γ1 + u * Γ2) / n
    a2 - a1 / u - 2 * a0 =
      (u / n) * (Γ2 + Γ1 / u - (2 + 1 / u ^ 2) * Γ0) := by
  dsimp only
  field_simp [hn, hu.ne']
  ring

theorem inverse_magnetic_square {n u : ℝ} (hn : n ≠ 0) (hu : 0 < u) (Γ0 : ℝ) :
    n ^ 2 / u ^ 2 * (u * Γ0 / n) ^ 2 = Γ0 ^ 2 := by
  field_simp [hn, hu.ne']

/-- Multiplication by n/u turns the raw nonlinear term into the normalized one. -/
theorem normalize_nonlinear_source (n u a0 H : ℝ) :
    (n / u) * (-4 * a0 * H + 2 * a0 * H ^ 2) =
      -4 * (n * a0 / u) * H + 2 * (n * a0 / u) * H ^ 2 := by
  simp only [div_eq_mul_inv]
  ring

theorem normalize_inverse_nonlinear_source {n u : ℝ}
    (hn : n ≠ 0) (hu : 0 < u) (Γ0 H : ℝ) :
    (n / u) * (-4 * (u * Γ0 / n) * H + 2 * (u * Γ0 / n) * H ^ 2) =
      -4 * Γ0 * H + 2 * Γ0 * H ^ 2 := by
  rw [normalize_nonlinear_source, normalize_inverse hn hu]

end GiantVortex.RadialMagneticNormalization
end
