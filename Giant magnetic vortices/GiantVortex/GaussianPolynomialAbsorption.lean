module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Checked ordinary analytic helper.

Elementary numeric absorption of arbitrary polynomial weights into a Gaussian.
For X=1+y^2>=1, sqrt(X)<=X. The pinned exponential-series estimate
Real.pow_div_factorial_le_exp applied to cX gives
  (cX)^n <= exp(cX)*n!.
Multiplying by exp(-cX), using the exact inverse exponential identity, and
dividing by positive c^n bounds X^n*exp(-cX) by n!/c^n. Finally
exp(-cy^2)=exp(c)*exp(-cX) gives the displayed explicit constant on all Real.

For d<c, apply this estimate to the positive gap c-d and factor the original
Gaussian into exp(-(c-d)y^2)*exp(-dy^2). This supplies a positive common B
before every real y, with no compactness, profile, endpoint, derivative,
parameter-family, or faster-decay premise. The slower rate d need not be
positive for this purely numeric implication.
-/

public section

namespace GiantVortex.GaussianPolynomialAbsorption

/-- Every bracket-polynomial times a positive-rate Gaussian has an explicit
finite bound on the entire real line. -/
theorem sqrt_polynomial_mul_gaussian_le (n : ℕ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Real.sqrt (1 + y ^ 2) ^ n * Real.exp (-c * y ^ 2) ≤
      Real.exp c * (n.factorial : ℝ) / c ^ n := by
  let X : ℝ := 1 + y ^ 2
  have hXone : 1 ≤ X := by dsimp only [X]; nlinarith only [sq_nonneg y]
  have hX : 0 ≤ X := (by norm_num : (0 : ℝ) ≤ 1).trans hXone
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hXone)
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcpow : 0 < c ^ n := pow_pos hc n
  have hTaylor : (c * X) ^ n ≤ Real.exp (c * X) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (c * X) (mul_nonneg hc.le hX) n)
  have hexp : Real.exp (c * X) * Real.exp (-(c * X)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hproduct : (c * X) ^ n * Real.exp (-(c * X)) ≤ (n.factorial : ℝ) := by
    calc
      (c * X) ^ n * Real.exp (-(c * X)) ≤
          (Real.exp (c * X) * (n.factorial : ℝ)) * Real.exp (-(c * X)) :=
        mul_le_mul_of_nonneg_right hTaylor (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * (Real.exp (c * X) * Real.exp (-(c * X))) := by ring
      _ = (n.factorial : ℝ) := by rw [hexp, mul_one]
  have hpoly : X ^ n * Real.exp (-(c * X)) ≤ (n.factorial : ℝ) / c ^ n := by
    apply (le_div_iff₀ hcpow).mpr
    calc
      (X ^ n * Real.exp (-(c * X))) * c ^ n =
          (c * X) ^ n * Real.exp (-(c * X)) := by rw [mul_pow]; ring
      _ ≤ (n.factorial : ℝ) := hproduct
  have hsplit : Real.exp (-c * y ^ 2) = Real.exp c * Real.exp (-(c * X)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [X]
    ring
  change Real.sqrt X ^ n * Real.exp (-c * y ^ 2) ≤ _
  calc
    Real.sqrt X ^ n * Real.exp (-c * y ^ 2) ≤ X ^ n * Real.exp (-c * y ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg X) hsqrt n)
        (Real.exp_pos _).le
    _ = Real.exp c * (X ^ n * Real.exp (-(c * X))) := by rw [hsplit]; ring
    _ ≤ Real.exp c * ((n.factorial : ℝ) / c ^ n) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = Real.exp c * (n.factorial : ℝ) / c ^ n := by ring

/-- A polynomial weight is absorbed by any strictly positive gap between
Gaussian rates. One positive coefficient controls every real y. -/
theorem exists_slower_gaussian_bound (n : ℕ) {A c d : ℝ}
    (hA : 0 < A) (hdc : d < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ,
      A * Real.sqrt (1 + y ^ 2) ^ n * Real.exp (-c * y ^ 2) ≤
        B * Real.exp (-d * y ^ 2) := by
  have hgap : 0 < c - d := sub_pos.mpr hdc
  let K : ℝ := Real.exp (c - d) * (n.factorial : ℝ) / (c - d) ^ n
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hK : 0 < K :=
    div_pos (mul_pos (Real.exp_pos _) hfac) (pow_pos hgap n)
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro y
  have hbound : Real.sqrt (1 + y ^ 2) ^ n * Real.exp (-(c - d) * y ^ 2) ≤ K :=
    sqrt_polynomial_mul_gaussian_le n hgap y
  have hsplit : Real.exp (-c * y ^ 2) =
      Real.exp (-(c - d) * y ^ 2) * Real.exp (-d * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    A * Real.sqrt (1 + y ^ 2) ^ n * Real.exp (-c * y ^ 2) =
        (A * (Real.sqrt (1 + y ^ 2) ^ n * Real.exp (-(c - d) * y ^ 2))) *
          Real.exp (-d * y ^ 2) := by rw [hsplit]; ring
    _ ≤ (A * K) * Real.exp (-d * y ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hA.le) (Real.exp_pos _).le

end GiantVortex.GaussianPolynomialAbsorption

end
