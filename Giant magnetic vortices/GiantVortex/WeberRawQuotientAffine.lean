module

public import GiantVortex.PrivateRawVolterraTools
public import GiantVortex.PrivateWeberRawUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual unrestricted raw quotients produce their own bounded carrier,
zero terminal flux constant, and affine Volterra equation. -/

public section
open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberRawQuotientAffine

open WeberActualModelKernel PrivateWeightedVolterra PrivateRawVolterraTools

@[expose] def rawSolution {c : ℝ} (ν : ℝ) (q : C(Iic c, ℝ))
    (W : C(Iic c, ℝ × ℝ)) : Prop :=
  ∀ x : Iic c,
    HasDerivWithinAt (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).1)
      (W x).2 (Iic c) (x : ℝ) ∧
    HasDerivWithinAt (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).2)
      ((((x : ℝ) ^ 2 / 4 - ν / 2) + q x) * (W x).1) (Iic c) (x : ℝ)

theorem exists_bounded_quotient_affine {ν κ X A : ℝ} (hν : 0 < ν)
    (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D E : C(Iic (-κ), ℝ))
    (hDE : ∀ x : Iic (-κ),
      HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
      HasDerivWithinAt (clamp E) (((x : ℝ) ^ 2 / 4 - ν / 2) * D x)
        (Iic (-κ)) (x : ℝ))
    (hcomp : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (W : C(Iic (-X), ℝ × ℝ)) (hW : rawSolution ν q W)
    (hA : Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) :
    ∃ f : Iic (-X) →ᵇ ℝ,
      (∀ x : Iic (-X), f x = (W x).1 / clamp D x) ∧
      (∀ x : Iic (-X), clamp D x * (W x).2 - clamp E x * (W x).1 =
        ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF f t) ∧
      (∀ x : Iic (-X), f x = A +
        ∫ t : ℝ in Iic (x : ℝ), kernel D x t * clamp q t * extendBCF f t) := by
  have hpos : ∀ y, 0 < D y := fun y => (hcomp y).2.1
  have hbc : -X ≤ -κ := neg_le_neg hX
  have hsub : Iic (-X) ⊆ Iic (-κ) := Iic_subset_Iic.mpr hbc
  let v : C(Iic (-X), ℝ) :=
    ⟨fun x => (W x).1 / clamp D x,
      (continuous_fst.comp W.continuous).div
        ((clamp_continuous D).comp continuous_subtype_val)
        (fun x => (clamp_pos D hpos x).ne')⟩
  obtain ⟨f, hfe⟩ := PrivateRawRayQuotient.exists_bcf_of_finite_limit v hA
  let u : ℝ → ℝ := fun t => (W ⟨min t (-X), min_le_right t (-X)⟩).1
  let up : ℝ → ℝ := fun t => (W ⟨min t (-X), min_le_right t (-X)⟩).2
  let p : ℝ → ℝ := fun t => t ^ 2 / 4 - ν / 2
  let vp : ℝ → ℝ := fun t => (up t * clamp D t - u t * clamp E t) / clamp D t ^ 2
  let J : ℝ → ℝ := fun x =>
    ∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t
  let L : ℝ → ℝ := fun x =>
    ∫ t : ℝ in Iic x, kernel D x t * clamp q t * extendBCF f t
  have hext (x : ℝ) (hx : x ≤ -X) : extendBCF f x = u x / clamp D x := by
    simpa only [extendBCF, u, v, ContinuousMap.coe_mk, min_eq_left hx] using hfe ⟨x, hx⟩
  have hWj (x : ℝ) (hx : x ≤ -X) :
      HasDerivWithinAt u (up x) (Iic (-X)) x ∧
      HasDerivWithinAt up ((p x + clamp q x) * u x) (Iic (-X)) x := by
    simpa only [u, up, p, clamp, min_eq_left hx] using hW ⟨x, hx⟩
  have hDj (x : ℝ) (hx : x ≤ -X) :
      HasDerivWithinAt (clamp D) (clamp E x) (Iic (-X)) x ∧
      HasDerivWithinAt (clamp E) (p x * clamp D x) (Iic (-X)) x := by
    have hxκ := hx.trans hbc
    exact ⟨by simpa only [clamp_apply E hxκ] using ((hDE ⟨x, hxκ⟩).1.mono hsub),
      by simpa only [clamp_apply D hxκ, p] using ((hDE ⟨x, hxκ⟩).2.mono hsub)⟩
  have hJd (x : ℝ) (hx : x ≤ -X) :
      HasDerivWithinAt J (clamp q x * clamp D x * u x) (Iic (-X)) x := by
    convert first_primitive_hasDerivWithinAt hκone hX D (fun y => (hcomp y).2) q hq f hx using 1
    rw [hext x hx]
    field_simp [(clamp_pos D hpos x).ne']
  obtain ⟨b, hflux⟩ := PrivateRawRayQuotient.exists_terminal_constant
    p (clamp q) u up (clamp D) (clamp E) J
    (fun x hx => (hWj x hx).1) (fun x hx => (hWj x hx).2)
    (fun x hx => (hDj x hx).1) (fun x hx => (hDj x hx).2) hJd
  have hvd (x : ℝ) (hx : x ≤ -X) :
      HasDerivWithinAt (fun t => u t / clamp D t) (vp x) (Iic (-X)) x :=
    PrivateRawRayQuotient.quotient_hasDerivWithinAt u up (clamp D) (clamp E)
      (hWj x hx).1 (hDj x hx).1 (clamp_pos D hpos x).ne'
  have hfluxv (x : ℝ) (hx : x ≤ -X) : clamp D x ^ 2 * vp x = b + J x := by
    calc
      clamp D x ^ 2 * vp x = clamp D x * up x - clamp E x * u x := by
        dsimp only [vp]
        field_simp [(clamp_pos D hpos x).ne']
      _ = b + J x := hflux x hx
  have hDzero : Tendsto (clamp D) atBot (𝓝 0) := by
    apply squeeze_zero' (g := fun x => (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x)
      (Eventually.of_forall (fun x => (clamp_pos D hpos x).le))
    · filter_upwards [Iic_mem_atBot (-κ)] with x hx
      rw [clamp_apply D hx]
      exact (hcomp ⟨x, hx⟩).2.2
    · simpa only [mul_zero] using
        (PrivateWeberRawUniqueness.weight_tendsto_zero ν).const_mul (9 / 7 : ℝ)
  have hJzero : Tendsto J atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  have hLderiv (x : ℝ) (hx : x ≤ -X) :
      HasDerivWithinAt L ((clamp D x ^ 2)⁻¹ * J x) (Iic (-X)) x :=
    volterra_hasDerivWithinAt hν hκone hcut hX D hcomp q hq f hx
  have hbK : ∀ x ≤ -X, ∀ t ≤ -X, ‖kernel D x t‖ ≤ 16 * weight t := by
    intro x hx t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg D x t)]
    simpa only [weight, div_eq_mul_inv] using
      kernel_le_weight hν hκone hcut D hcomp (ht.trans hbc) (hx.trans hbc)
  have hLzero : Tendsto L atBot (𝓝 0) :=
    triangle_tendsto_zero (density_integrable q hq) (norm_weightedKernel_le (kernel D) q hbK) f
  have hvlimit : Tendsto (fun t => u t / clamp D t) atBot (𝓝 A) :=
    PrivateWeberRawUniqueness.normalization_to_ambient (fun x => (W x).1) (clamp D) hA
  obtain ⟨hb, haf⟩ := PrivateRawVolterraAffine.eq_affine_of_flux
    (fun t => u t / clamp D t) vp (clamp D) J L hvd
    (fun x _ => clamp_pos D hpos x) hDzero hJzero hvlimit hfluxv hLderiv hLzero
  refine ⟨f, hfe, ?_, ?_⟩
  · intro x
    have he := hflux x x.property
    rw [hb, zero_add] at he
    simpa only [u, up, min_eq_left x.property] using he
  · intro x
    have he := haf x x.property
    rw [← hext x x.property] at he
    simpa only [extendBCF, min_eq_left x.property, L] using he

end GiantVortex.WeberRawQuotientAffine

end
