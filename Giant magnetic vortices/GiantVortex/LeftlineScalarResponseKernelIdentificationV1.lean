module

public import GiantVortex.LeftlineScalarPrimitiveMomentProducerV1
public import GiantVortex.LeftlineScalarNestedKernelIdentityV1
public import GiantVortex.LeftlineDampedScalarReflectionV1
import Mathlib.Tactic.Ring

/-! Identify the actual normalized inhomogeneous scalar response with the
actual integral operator used in the coupled contraction. Actual g/outer
L1 are supplied by the Gaussian forcing producer; primitive-product L1 is
produced here from the genuine coefficient Gaussian and kernel bound. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineScalarResponseKernelIdentificationV1

open WeberActualModelKernel LeftlineScalarPrimitiveMomentProducerV1
open LeftlineScalarNestedKernelIdentityV1 LeftlineDampedScalarReflectionV1

/-- A literal response formula is an output of the actual forced-state
constructor. This consumer proves its normalized actual kernel formula,
producing the remaining primitive-product L1 instead of assuming it. -/
theorem actual_response_ratio_eq_kernel {c C Q b : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (D q S : C(Iic c, ℝ))
    (hD : ∀ x, 0 < D x)
    (hK : ∀ x t : ℝ, x ≤ c → t ≤ c → kernel D x t ≤ C)
    (hq : ∀ t : ℝ, t ≤ c → |clamp q t| ≤ Q * exp (-b * t ^ 2))
    (F : Iic c →ᵇ ℝ)
    (hg : IntegrableOn (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF F t) (Iic c))
    (hOuter : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF F t) (Iic c))
    (hS : ∀ x : Iic c, S x = D x *
      (∫ s : ℝ in Iic x.val, (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF F t)) :
    ∀ x : Iic c, S x / D x =
      ∫ t : ℝ in Iic x.val, kernel D x t * clamp q t * extendBCF F t := by
  have hi := actual_primitive_product_and_kernel_rows_integrable hC hb D q hD hK hq F
  have hc : Continuous (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF F t) :=
    (((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous F)
  intro x
  have hn := scalar_kernel_eq_nested_integral D hD
    (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF F t)
    hg hc.continuousOn hi.2.1 hOuter x.property
  calc
    S x / D x = (∫ s : ℝ in Iic x.val, (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF F t) := by
      rw [hS x]
      exact mul_div_cancel_left₀ _ (hD x).ne'
    _ = (∫ t : ℝ in Iic x.val, kernel D x t * (clamp D t ^ 2)⁻¹ *
        (clamp D t ^ 2 * clamp q t * extendBCF F t)) := hn.2.symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro t _ht
      change kernel D x t * (clamp D t ^ 2)⁻¹ *
        (clamp D t ^ 2 * clamp q t * extendBCF F t) =
          kernel D x t * clamp q t * extendBCF F t
      have hnD := pow_ne_zero 2 (clamp_pos D hD t).ne'
      calc
        _ = kernel D x t * ((clamp D t ^ 2)⁻¹ * clamp D t ^ 2) *
            clamp q t * extendBCF F t := by ring
        _ = _ := by rw [inv_mul_cancel₀ hnD, mul_one]

/-- The same actual scalar response is exactly the Gaussian times the
literal damped positive-carrier operator, with its actual reflected input. -/
theorem actual_response_ratio_eq_damped_integral {Y C Q b : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (D q S : C(Iic (-Y), ℝ))
    (hD : ∀ x, 0 < D x)
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hq : ∀ t : ℝ, t ≤ -Y → |clamp q t| ≤ Q * exp (-b * t ^ 2))
    (v : Ici Y →ᵇ ℝ) (w : Iic (-Y) →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-Y), w y = v
      ⟨-(y : ℝ), by change Y ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩)
    (hg : IntegrableOn (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF w t) (Iic (-Y)))
    (hOuter : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF w t) (Iic (-Y)))
    (hS : ∀ x : Iic (-Y), S x = D x *
      (∫ s : ℝ in Iic x.val, (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF w t))
    (d : ℝ) :
    ∀ y : Iic (-Y), S y / D y = exp (-d * y.val ^ 2) *
      (∫ t : ℝ in Ici 0, LeftlineDampedScalarRowV1.dampedScalarRow D q d
        (projIci Y (-y.val)) (projIci 0 t) * v (projIci Y (Y + t))) := by
  have hid := actual_response_ratio_eq_kernel hC hb D q S hD hK hq w hg hOuter hS
  have hi := actual_primitive_product_and_kernel_rows_integrable hC hb D q hD hK hq w
  intro y
  have hy : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
  let r : Ici Y := ⟨-y.val, hy⟩
  have htransport := damped_scalar_integral_extract_output_gaussian
    hC D q hD hK hi.1 v w hreflect d r
  have hproj : projIci Y (-y.val) = r := projIci_of_mem hy
  rw [hid y, hproj]
  simpa only [r, neg_neg, neg_sq] using htransport.2.symm

end GiantVortex.LeftlineScalarResponseKernelIdentificationV1

end
