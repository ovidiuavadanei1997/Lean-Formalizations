module

public import GiantVortex.LeftlineGreenWeightDominatedContinuityV1
public import GiantVortex.LeftlineODEVelocityContinuityV1
public import GiantVortex.LeftlineMagneticWeightMembershipV1
public import GiantVortex.WeberGaussianSlope

/-! Literal actual magnetic Green weights as continuous maps. Joint velocity
continuity is a conclusion of actual compatible jets and the proved joint
position/forcing continuity. No parameter continuity of velocity is assumed. -/

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineGreenWeightFamilyV1

open WeberActualModelKernel

/-- The actual source frequency window admits a single integrable Gaussian
envelope and first moment before k. Combined with the produced h0 bound,
this supplies the natural common-envelope inputs of the continuity theorem. -/
theorem common_gaussian_envelope_moments {klo U Y : ℝ}
    (hklo : 0 < klo) (hU : 0 ≤ U) (hY : 1 ≤ Y) :
    IntegrableOn (fun t : ℝ => U * PrivateGaussianMoments.density 2 klo (-t)) (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * (U * PrivateGaussianMoments.density 2 klo (-t))) (Iic (-Y)) ∧
      ∀ k ∈ Icc klo 2, ∀ t ∈ Iic (-Y),
        U * PrivateGaussianMoments.density k k (-t) ≤
          U * PrivateGaussianMoments.density 2 klo (-t) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hρ2 := WeberGaussianMass.negative_density_integrable 2 hklo (by linarith only [hYpos] : -Y < 0)
  have hρ3 := WeberGaussianMass.negative_density_integrable 3 hklo (by linarith only [hYpos] : -Y < 0)
  have hmoment : IntegrableOn
      (fun t : ℝ => t * (U * PrivateGaussianMoments.density 2 klo (-t))) (Iic (-Y)) := by
    have hraw : IntegrableOn
        (fun t : ℝ => (-U) * PrivateGaussianMoments.density 3 klo (-t)) (Iic (-Y)) :=
      hρ3.const_mul (-U)
    apply hraw.congr_fun ?_ measurableSet_Iic
    intro t ht
    have htY : t ≤ -Y := ht
    have ht0 : 0 < -t := by linarith only [htY, hYpos]
    change (-U) * PrivateGaussianMoments.density 3 klo (-t) =
      t * (U * PrivateGaussianMoments.density 2 klo (-t))
    rw [show (3 : ℝ) = 2 + 1 by norm_num,
      PrivateGaussianMoments.density_shift 2 klo ht0]
    ring
  refine ⟨hρ2.const_mul U, hmoment, ?_⟩
  intro k hk t ht
  have htY : t ≤ -Y := ht
  have hx : 1 ≤ -t := by linarith only [htY, hY]
  have hxpos : 0 < -t := zero_lt_one.trans_le hx
  have hp := Real.rpow_le_rpow_of_exponent_le hx hk.2
  have he : Real.exp (-k * (-t) ^ 2) ≤ Real.exp (-klo * (-t) ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hk.1 (sq_nonneg (-t))]
  apply mul_le_mul_of_nonneg_left ?_ hU
  exact mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_pos_of_pos hxpos 2).le

/-- Actual common envelope moments and joint coefficient continuity produce
the two literal Green continuous-map families, their joint continuity and
both compatible within jets. Strict positivity is inherited when the actual
input is positive on its whole ray. The constructors use the literal
integrals; no selection or physical-family fallback is introduced. -/
theorem exists_literal_green_weight_families {A : Type*} [MetricSpace A] {b : ℝ}
    (h : A → C(Iic b, ℝ))
    (hjoint : Continuous (fun z : A × Iic b => h z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Iic b))
    (htw : IntegrableOn (fun t : ℝ => t * w t) (Iic b))
    (hbound : ∀ (a : A) (t : Iic b), |h a t| ≤ w t.val) :
    ∃ p p1 : A → C(Iic b, ℝ),
      Continuous (fun z : A × Iic b => p z.1 z.2) ∧
      Continuous (fun z : A × Iic b => p1 z.1 z.2) ∧
      ∀ a : A, IntegrableOn (clamp (h a)) (Iic b) ∧
        IntegrableOn (fun t : ℝ => t * clamp (h a) t) (Iic b) ∧
        ∀ y : Iic b,
          p a y = (∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h a) t) ∧
          p1 a y = (∫ t : ℝ in Iic y.val, clamp (h a) t) ∧
          HasDerivWithinAt (clamp (p a)) (p1 a y) (Iic b) y.val ∧
          HasDerivWithinAt (clamp (p1 a)) (h a y) (Iic b) y.val ∧
          ((∀ t : Iic b, 0 < h a t) → 0 < p a y ∧ 0 < p1 a y) := by
  have hprep := envelope_moments_and_causal_integral h w hw htw hbound
  have hpjoint := green_position_joint_continuous h hjoint w hw htw hbound
  have hjets (a : A) (y : Iic b) :=
    LeftlineMagneticGreen.green_integrable_jets (clamp_continuous (h a))
      (hprep.2 a).1 (hprep.2 a).2.1 y.val y.property
  let p : A → C(Iic b, ℝ) := fun a =>
    ⟨fun y => ∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h a) t,
      hpjoint.comp (continuous_const.prodMk continuous_id)⟩
  have hvc (a : A) :
      ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, clamp (h a) t) (Iic b) := by
    intro y hy
    exact (hjets a ⟨y, hy⟩).2.2.continuousWithinAt
  let p1 : A → C(Iic b, ℝ) := fun a =>
    ⟨fun y => ∫ t : ℝ in Iic y.val, clamp (h a) t, (hvc a).domRestrict⟩
  have hpp (a : A) (y : Iic b) :
      HasDerivWithinAt (clamp (p a)) (p1 a y) (Iic b) y.val := by
    apply (hjets a y).2.1.congr_of_mem ?_ y.property
    intro x hx
    rw [clamp_apply (p a) hx]
    rfl
  have hp1p (a : A) (y : Iic b) :
      HasDerivWithinAt (clamp (p1 a)) (h a y) (Iic b) y.val := by
    have hd := (hjets a y).2.2
    rw [clamp_apply (h a) y.property] at hd
    apply hd.congr_of_mem ?_ y.property
    intro x hx
    rw [clamp_apply (p1 a) hx]
    rfl
  have hpcont : Continuous (fun z : A × Iic b => p z.1 z.2) := hpjoint
  have hp1joint : Continuous (fun z : A × Iic b => p1 z.1 z.2) :=
    LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous
      p p1 h hpcont hjoint hpp hp1p
  refine ⟨p, p1, hpcont, hp1joint, ?_⟩
  intro a
  refine ⟨(hprep.2 a).1, (hprep.2 a).2.1, ?_⟩
  intro y
  refine ⟨rfl, rfl, hpp a y, hp1p a y, ?_⟩
  intro hpos
  apply LeftlineMagneticWeightMembershipV1.green_weights_pos ?_
    (hprep.2 a).1 (hprep.2 a).2.1 y.val y.property
  intro t ht
  rw [clamp_apply (h a) ht]
  exact hpos ⟨t, ht⟩

end GiantVortex.LeftlineGreenWeightFamilyV1

end
