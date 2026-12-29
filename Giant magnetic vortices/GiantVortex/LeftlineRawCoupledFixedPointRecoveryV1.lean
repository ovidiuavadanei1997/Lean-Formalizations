module

public import GiantVortex.LeftlineDampedMagneticResponseJetsV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Raw coupled completeness: the previously PRODUCED raw magnetic Green
identity and scalar ratio identity enter the actual damped BCF fixed-point
equation. Actual forcing moments and Green-kernel integrability are produced
before splitting any improper integral. These are ordinary consumers, not
additional hypotheses of the public source theorem. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineRawCoupledFixedPointRecoveryV1

open WeberActualModelKernel DampedMagneticGreen DampedMagneticResponse

/-- Actual raw position recovery gives the coupled fixed-point equation for
the SAME reflected magnetic BCF. No scalar weighted class, zero flux, outer
integrability or nonzero-amplitude premise is supplied. -/
theorem raw_reflected_coupled_fixedPoint_of_actual_green_recovery
    {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 < d) (A : ℝ)
    (D p h0 dc rr σ ξ ψ : C(Iic (-Y), ℝ))
    (hD : ∀ y, 0 < D y) (hp : ∀ y, 0 < p y)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (H S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hH : ∀ (F : Ici Y →ᵇ ℝ) (r : Ici Y), H F r =
      ∫ t : ℝ in Ici 0, dampedMagneticRow hY h0 p hp d r (projIci 0 t) *
        F (projIci Y (Y + t)))
    (hM : ∀ (F : Ici Y →ᵇ ℝ) (r : Ici Y), M F r =
      (clamp σ (-r.val) * exp (d * r.val ^ 2)) * F r)
    (v : Ici Y →ᵇ ℝ)
    (hψ : ∀ y : Iic (-Y), ψ y = p y * v (projIci Y (-y.val)))
    (hξ : ∀ y : Iic (-Y), ξ y / D y = A + exp (-d * y.val ^ 2) * S v (projIci Y (-y.val)))
    (hdc : ∀ y : Iic (-Y), dc y * D y = h0 y)
    (hσ : ∀ y : Iic (-Y), σ y * h0 y = rr y * p y)
    (hpGreen : ∀ y : Iic (-Y), p y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp h0 t)
    (hrawGreen : ∀ y : Iic (-Y), ψ y = ∫ t : ℝ in Iic y.val, (y.val - t) *
      (clamp dc t * clamp ξ t + clamp rr t * clamp ψ t)) :
    let F := (S + M) v
    let g := fun t : ℝ => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
    let raw := fun t : ℝ => clamp dc t * clamp ξ t + clamp rr t * clamp ψ t
    Continuous g ∧ IntegrableOn g (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * g t) (Iic (-Y)) ∧
      IntegrableOn raw (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * raw t) (Iic (-Y)) ∧
      (∀ y : Iic (-Y),
        IntegrableOn (fun t : ℝ => (y.val - t) * clamp h0 t) (Iic y.val) ∧
        IntegrableOn (fun t : ℝ => (y.val - t) * g t) (Iic y.val) ∧
        raw y.val = A * h0 y + g y.val ∧
        ψ y = A * p y + ∫ t : ℝ in Iic y.val, (y.val - t) * g t) ∧
      v = A • (1 : Ici Y →ᵇ ℝ) + H F := by
  let F : Ici Y →ᵇ ℝ := (S + M) v
  let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
  let raw : ℝ → ℝ := fun t => clamp dc t * clamp ξ t + clamp rr t * clamp ψ t
  have hMom := damped_forcing_actual_moments hd h0 hh0 hth0 F
  have hforce : ∀ y : Iic (-Y), raw y.val = A * h0 y + g y.val := by
    intro y
    let r : Ici Y := projIci Y (-y.val)
    have hyr : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
    have hrval : r.val = -y.val := max_eq_right hyr
    have hMx : M v r = (σ y * exp (d * y.val ^ 2)) * v r := by
      rw [hM v r, hrval, neg_neg, neg_sq, clamp_apply σ y.property]
    have hFx : F r = S v r + (σ y * exp (d * y.val ^ 2)) * v r := by
      change (S v + M v) r = _
      rw [BoundedContinuousFunction.add_apply, hMx]
    have hξeq : ξ y = (A + exp (-d * y.val ^ 2) * S v r) * D y :=
      (div_eq_iff (hD y).ne').mp (hξ y)
    have hcancel : exp (-d * y.val ^ 2) * exp (d * y.val ^ 2) = 1 := by
      rw [← exp_add, show -d * y.val ^ 2 + d * y.val ^ 2 = 0 by ring, exp_zero]
    change clamp dc y.val * clamp ξ y.val + clamp rr y.val * clamp ψ y.val =
      A * h0 y + clamp h0 y.val * exp (-d * y.val ^ 2) * F r
    rw [clamp_apply dc y.property, clamp_apply ξ y.property, clamp_apply rr y.property,
      clamp_apply ψ y.property, clamp_apply h0 y.property]
    calc
      dc y * ξ y + rr y * ψ y = (dc y * D y) *
          (A + exp (-d * y.val ^ 2) * S v r) + (rr y * p y) * v r := by
        rw [hξeq, hψ y]
        ring
      _ = h0 y * (A + exp (-d * y.val ^ 2) * S v r) + (σ y * h0 y) * v r := by
        rw [hdc y, ← hσ y]
      _ = A * h0 y + h0 y * exp (-d * y.val ^ 2) * S v r + h0 y * σ y * v r := by ring
      _ = A * h0 y + h0 y * exp (-d * y.val ^ 2) * S v r +
          h0 y * σ y * (exp (-d * y.val ^ 2) * exp (d * y.val ^ 2)) * v r := by
        rw [hcancel]
        ring
      _ = A * h0 y + h0 y * exp (-d * y.val ^ 2) * F r := by rw [hFx]; ring
  have hforceR : ∀ t ∈ Iic (-Y), raw t = A * clamp h0 t + g t := by
    intro t ht
    rw [clamp_apply h0 ht]
    exact hforce ⟨t, ht⟩
  have hRawL1 : IntegrableOn raw (Iic (-Y)) := by
    have hsum : IntegrableOn (fun t : ℝ => A * clamp h0 t + g t) (Iic (-Y)) :=
      (hh0.const_mul A).add hMom.2.1
    apply hsum.congr_fun _ measurableSet_Iic
    intro t ht
    exact (hforceR t ht).symm
  have htRawL1 : IntegrableOn (fun t : ℝ => t * raw t) (Iic (-Y)) := by
    have hsum : IntegrableOn (fun t : ℝ => A * (t * clamp h0 t) + t * g t) (Iic (-Y)) :=
      (hth0.const_mul A).add hMom.2.2
    apply hsum.congr_fun _ measurableSet_Iic
    intro t ht
    change A * (t * clamp h0 t) + t * g t = t * raw t
    rw [hforceR t ht]
    ring
  have hGreen : ∀ y : Iic (-Y),
      IntegrableOn (fun t : ℝ => (y.val - t) * clamp h0 t) (Iic y.val) ∧
      IntegrableOn (fun t : ℝ => (y.val - t) * g t) (Iic y.val) ∧
      ψ y = A * p y + ∫ t : ℝ in Iic y.val, (y.val - t) * g t := by
    intro y
    have hk0 := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hh0 hth0 y.property
    have hkg := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hMom.2.1 hMom.2.2 y.property
    refine ⟨hk0, hkg, ?_⟩
    rw [hrawGreen y, hpGreen y]
    calc
      (∫ t : ℝ in Iic y.val, (y.val - t) * raw t) = ∫ t : ℝ in Iic y.val,
          A * ((y.val - t) * clamp h0 t) + (y.val - t) * g t := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        change (y.val - t) * raw t = A * ((y.val - t) * clamp h0 t) + (y.val - t) * g t
        rw [hforceR t (le_trans ht y.property)]
        ring
      _ = _ := by rw [integral_add (hk0.const_mul A) hkg, integral_const_mul]
  refine ⟨hMom.1, hMom.2.1, hMom.2.2, hRawL1, htRawL1,
    fun y => ⟨(hGreen y).1, (hGreen y).2.1, hforce y, (hGreen y).2.2⟩, ?_⟩
  ext r
  let y : Iic (-Y) := ⟨-r.val, neg_le_neg r.property⟩
  have hyproj : projIci Y (-y.val) = r := by
    apply Subtype.ext
    change max Y (- -r.val) = r.val
    rw [neg_neg, max_eq_right r.property]
  have hresponse := damped_row_integral_eq_green hY hd h0 p hp hh0 hth0 F r
  have hnorm : (∫ t : ℝ in Iic y.val, (y.val - t) * g t) / p y = H F r := by
    rw [hH F r]
    simpa only [y, clamp_apply p (neg_le_neg r.property)] using hresponse.2.2
  rw [BoundedContinuousFunction.add_apply]
  change v r = A * 1 + H F r
  rw [mul_one]
  calc
    v r = ψ y / p y := by rw [hψ y, hyproj]; exact (mul_div_cancel_left₀ _ (hp y).ne').symm
    _ = A + (∫ t : ℝ in Iic y.val, (y.val - t) * g t) / p y := by
      rw [(hGreen y).2.2]
      field_simp [(hp y).ne']
    _ = A + H F r := by rw [hnorm]

end GiantVortex.LeftlineRawCoupledFixedPointRecoveryV1

end
