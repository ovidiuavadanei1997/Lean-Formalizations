module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact scalar coordinate scaling: both source potentials and the
coefficient-one physical Gaussian normalization retain every lambda factor. -/

public section

open Real Set

namespace GiantVortex.LeftlineInterfaceScalarScalingAlgebraV1

/-- The inverse-square potential factor cancels the second-derivative scale,
leaving the distinct source potentials j=1 and j=3 literally intact. -/
theorem scaled_scalar_potential (β : Ioo (0 : ℝ) 4) (j y : ℝ) :
    let k : ℝ := Real.sqrt (β : ℝ)
    let lam : ℝ := Real.sqrt (2 * k)
    lam ^ 2 * ((lam * y) ^ 2 / 4 - k / 2 + (2 * k)⁻¹ *
      ((interfaceOrbit β).2 ((lam * y) / lam) ^ 2 -
        (β : ℝ) * ((lam * y) / lam) ^ 2 +
        j * (β : ℝ) * (interfaceOrbit β).1 ((lam * y) / lam) ^ 2)) =
      (interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (j * (interfaceOrbit β).1 y ^ 2 - 1) := by
  let k : ℝ := Real.sqrt (β : ℝ)
  let lam : ℝ := Real.sqrt (2 * k)
  have hk : 0 < k := Real.sqrt_pos.mpr β.property.1
  have hl : 0 < lam := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hlsq : lam ^ 2 = 2 * k := Real.sq_sqrt (mul_nonneg (by norm_num) hk.le)
  have hksq : k ^ 2 = (β : ℝ) := Real.sq_sqrt β.property.1.le
  change lam ^ 2 * ((lam * y) ^ 2 / 4 - k / 2 + (2 * k)⁻¹ *
      ((interfaceOrbit β).2 ((lam * y) / lam) ^ 2 -
        (β : ℝ) * ((lam * y) / lam) ^ 2 +
        j * (β : ℝ) * (interfaceOrbit β).1 ((lam * y) / lam) ^ 2)) = _
  rw [mul_div_cancel_left₀ y hl.ne', mul_pow, hlsq]
  rw [mul_add, ← mul_assoc (2 * k) (2 * k)⁻¹,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) hk.ne'), one_mul]
  rw [show (2 * k) * ((2 * k * y ^ 2) / 4 - k / 2) = k ^ 2 * y ^ 2 - k ^ 2 by ring,
    hksq]
  ring

/-- The chosen amplitude lam^(-a) gives coefficient-one normalization in
the physical Gaussian, not a residual parameter-dependent multiple. -/
theorem scaled_model_weight (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    let k : ℝ := Real.sqrt (β : ℝ)
    let lam : ℝ := Real.sqrt (2 * k)
    let a : ℝ := (k - 1) / 2
    Real.rpow lam (-a) *
      (Real.rpow |lam * y| a * Real.exp (-((lam * y) ^ 2) / 4)) =
      Real.rpow |y| a * Real.exp (-k * y ^ 2 / 2) := by
  let k : ℝ := Real.sqrt (β : ℝ)
  let lam : ℝ := Real.sqrt (2 * k)
  let a : ℝ := (k - 1) / 2
  have hk : 0 < k := Real.sqrt_pos.mpr β.property.1
  have hl : 0 < lam := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hlsq : lam ^ 2 = 2 * k := Real.sq_sqrt (mul_nonneg (by norm_num) hk.le)
  change Real.rpow lam (-a) * (Real.rpow |lam * y| a * Real.exp (-((lam * y) ^ 2) / 4)) = _
  simp only [Real.rpow_eq_pow]
  rw [abs_mul, abs_of_pos hl, Real.mul_rpow hl.le (abs_nonneg y), mul_pow, hlsq]
  rw [show -(2 * k * y ^ 2) / 4 = -k * y ^ 2 / 2 by ring,
    ← mul_assoc, ← mul_assoc, ← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, one_mul]

end GiantVortex.LeftlineInterfaceScalarScalingAlgebraV1

end
