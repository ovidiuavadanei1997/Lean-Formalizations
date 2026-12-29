module

public import GiantVortex.WeberActualFirstPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Differentiate the literal actual-D Volterra integral for every BCF input.
The two improper integrals used in the finite-primitive factorization are
proved integrable from weighted L1, before any fixed point is supplied. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberActualModelKernel

@[expose] noncomputable def inversePrimitive {c : ℝ} (D : C(Iic c, ℝ)) (b x : ℝ) : ℝ :=
  ∫ s : ℝ in b..x, (clamp D s ^ 2)⁻¹

theorem inversePrimitive_hasDerivAt {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ y, 0 < D y) (b x : ℝ) :
    HasDerivAt (inversePrimitive D b) (clamp D x ^ 2)⁻¹ x := by
  have hc := inverseSquare_continuous D hD
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) b x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem inversePrimitive_continuous {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ y, 0 < D y) (b : ℝ) : Continuous (inversePrimitive D b) := by
  have hd : Differentiable ℝ (inversePrimitive D b) :=
    fun x => (inversePrimitive_hasDerivAt D hD b x).differentiableAt
  exact hd.continuous

theorem kernel_eq_primitive_difference {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ y, 0 < D y) (b : ℝ) {t x : ℝ} (htx : t ≤ x) :
    kernel D x t = clamp D t ^ 2 *
      (inversePrimitive D b x - inversePrimitive D b t) := by
  have hc := inverseSquare_continuous D hD
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) b t) (hc.intervalIntegrable (μ := volume) t x)
  have hdiff : inversePrimitive D b x - inversePrimitive D b t =
      ∫ s : ℝ in t..x, (clamp D s ^ 2)⁻¹ := by
    dsimp only [inversePrimitive]
    linarith only [hadd]
  rw [hdiff, intervalIntegral.integral_of_le htx, ← integral_Icc_eq_integral_Ioc]
  rfl

theorem primitive_times_square_eq_neg_kernel {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ y, 0 < D y) {t b : ℝ} (htb : t ≤ b) :
    inversePrimitive D b t * clamp D t ^ 2 = -kernel D b t := by
  rw [kernel_eq_primitive_difference D hD b htb]
  simp only [inversePrimitive, intervalIntegral.integral_same, zero_sub, mul_neg, neg_neg]
  ring

theorem primitive_integrand_integrable {ν κ X : ℝ} (hν : 0 < ν)
    (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (f : Iic (-X) →ᵇ ℝ) :
    IntegrableOn (fun t : ℝ => inversePrimitive D (-X) t *
      (clamp D t ^ 2 * clamp q t * extendBCF f t)) (Iic (-X)) := by
  have hDpos : ∀ y, 0 < D y := fun y => (hD y).2.1
  have hc : Continuous (fun t : ℝ => inversePrimitive D (-X) t *
      (clamp D t ^ 2 * clamp q t * extendBCF f t)) :=
    (inversePrimitive_continuous D hDpos (-X)).mul
      ((((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous f))
  apply (hq.const_mul (16 * ‖f‖)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have htκ : t ≤ -κ := ht.trans (neg_le_neg hX)
  have hbκ : -X ≤ -κ := neg_le_neg hX
  have hid : inversePrimitive D (-X) t * (clamp D t ^ 2 * clamp q t * extendBCF f t) =
      -kernel D (-X) t * clamp q t * extendBCF f t := by
    rw [← mul_assoc, ← mul_assoc, primitive_times_square_eq_neg_kernel D hDpos ht]
  rw [hid, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (kernel_nonneg D (-X) t)]
  have hk := kernel_le_weight hν hκone hcut D hD htκ hbκ
  calc
    kernel D (-X) t * |clamp q t| * |extendBCF f t| ≤
        (16 / sqrt (1 + t ^ 2)) * |clamp q t| * ‖f‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
        (extendBCF_abs_le_norm f t) (abs_nonneg _) (by positivity)
    _ = (16 * ‖f‖) * ((sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) := by
      rw [div_eq_mul_inv]
      ring

theorem volterra_factorization {c b : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ y, 0 < D y) (q f : ℝ → ℝ)
    (hg : IntegrableOn (fun t : ℝ => clamp D t ^ 2 * q t * f t) (Iic b))
    (hPg : IntegrableOn (fun t : ℝ => inversePrimitive D b t *
      (clamp D t ^ 2 * q t * f t)) (Iic b)) {x : ℝ} (hx : x ≤ b) :
    (∫ t : ℝ in Iic x, kernel D x t * q t * f t) =
      inversePrimitive D b x * (∫ t : ℝ in Iic x, clamp D t ^ 2 * q t * f t) -
        ∫ t : ℝ in Iic x, inversePrimitive D b t * (clamp D t ^ 2 * q t * f t) := by
  have hgx := hg.mono_set (Iic_subset_Iic.mpr hx)
  have hPgx := hPg.mono_set (Iic_subset_Iic.mpr hx)
  rw [← integral_const_mul, ← integral_sub (hgx.const_mul _) hPgx]
  apply setIntegral_congr_fun measurableSet_Iic
  intro t ht
  dsimp only
  rw [kernel_eq_primitive_difference D hD b ht]
  ring

theorem volterra_hasDerivWithinAt {ν κ X : ℝ} (hν : 0 < ν)
    (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (f : Iic (-X) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -X) :
    HasDerivWithinAt
      (fun y : ℝ => ∫ t : ℝ in Iic y, kernel D y t * clamp q t * extendBCF f t)
      ((clamp D x ^ 2)⁻¹ *
        ∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t)
      (Iic (-X)) x := by
  have hDpos : ∀ y, 0 < D y := fun y => (hD y).2.1
  have hg := first_integrand_integrable hκone hX D (fun y => (hD y).2) q hq f
  have hPg := primitive_integrand_integrable hν hκone hcut hX D hD q hq f
  have hgc : Continuous (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF f t) :=
    (((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous f)
  have hJ := cumulative_hasDerivWithinAt hg hgc hx
  have hB := cumulative_hasDerivWithinAt hPg
    ((inversePrimitive_continuous D hDpos (-X)).mul hgc) hx
  have hP := (inversePrimitive_hasDerivAt D hDpos (-X) x).hasDerivWithinAt (s := Iic (-X))
  have hd := (hP.mul hJ).sub hB
  have he : ((clamp D x ^ 2)⁻¹ *
      (∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t) +
      inversePrimitive D (-X) x * (clamp D x ^ 2 * clamp q x * extendBCF f x)) -
      inversePrimitive D (-X) x * (clamp D x ^ 2 * clamp q x * extendBCF f x) =
      (clamp D x ^ 2)⁻¹ * ∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t := by ring
  rw [he] at hd
  apply hd.congr_of_mem ?_ hx
  intro y hy
  exact volterra_factorization D hDpos (clamp q) (extendBCF f) hg hPg hy

/-- The source flux derivative for the displayed Volterra slope, for every
bounded continuous input and on the full closed perturbation ray. -/
theorem volterra_flux_hasDerivWithinAt {ν κ X : ℝ} (hκone : 1 ≤ κ) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ), 0 < D y ∧
      D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (f : Iic (-X) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -X) :
    HasDerivWithinAt
      (fun y : ℝ => clamp D y ^ 2 * ((clamp D y ^ 2)⁻¹ *
        ∫ t : ℝ in Iic y, clamp D t ^ 2 * clamp q t * extendBCF f t))
      (clamp D x ^ 2 * clamp q x * extendBCF f x) (Iic (-X)) x := by
  have hd := first_primitive_hasDerivWithinAt hκone hX D hD q hq f hx
  apply hd.congr_of_mem ?_ hx
  intro y hy
  have hne : clamp D y ^ 2 ≠ 0 := pow_ne_zero 2 (clamp_pos D (fun z => (hD z).1) y).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end GiantVortex.WeberActualModelKernel

end
