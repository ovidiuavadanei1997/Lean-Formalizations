module

public import GiantVortex.LeftlineUniformScalarSlopePreludeV1
public import GiantVortex.LeftlineRawScalarRecoveryV1
public import GiantVortex.PrivateWeberConstructedState
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual inhomogeneous scalar flux, not a guessed Volterra equation,
produces the logarithmic correction. Actual forcing L1 is established before
the improper cumulative identity; the finite ratio kills its terminal
constant. Every cutoff and coefficient below is uniform in0<nu<=2. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineUniformScalarLogSlopeV1

open WeberActualModelKernel PrivateWeberModelKernel PrivateGaussianMoments

/-- Actual normalized model/perturbed states give the genuine cumulative
flux and a common Gaussian logarithmic correction. No bounded quotient,
Volterra equation, normalized derivative or slope is an input. -/
theorem actual_perturbed_flux_log_correction {ν X c Q : ℝ}
    (hν : 0 < ν) (hνtwo : ν ≤ 2) (hX : 4 ≤ X) (hc : 0 < c) (hQ : 0 ≤ Q)
    (D E U V q : C(Iic (-X), ℝ))
    (hDE : ∀ x : Iic (-X),
      HasDerivWithinAt (clamp D) (E x) (Iic (-X)) x.val ∧
      HasDerivWithinAt (clamp E) ((x.val ^ 2 / 4 - ν / 2) * D x) (Iic (-X)) x.val)
    (hDnorm : Tendsto (fun x : Iic (-X) => D x / weight ν x.val)
      (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)))
    (hUV : ∀ x : Iic (-X),
      HasDerivWithinAt (clamp U) (V x) (Iic (-X)) x.val ∧
      HasDerivWithinAt (clamp V) ((x.val ^ 2 / 4 - ν / 2 + q x) * U x) (Iic (-X)) x.val)
    (hUnorm : Tendsto (fun x : Iic (-X) => U x / weight ν x.val)
      (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)))
    (hUcone : ∀ x : Iic (-X), 0 < U x ∧
      (10 / 21 : ℝ) * weight ν x.val ≤ U x ∧ U x ≤ (12 / 7 : ℝ) * weight ν x.val)
    (hq : ∀ x : Iic (-X), |q x| ≤ Q * Real.exp (-c * x.val ^ 2)) :
    IntegrableOn (fun t : ℝ => clamp D t * (clamp q t * clamp U t)) (Iic (-X)) ∧
      ∀ x : Iic (-X),
        D x * V x - E x * U x =
          (∫ t : ℝ in Iic x.val, clamp D t * (clamp q t * clamp U t)) ∧
        |V x / U x - E x / D x| ≤
          ((162 / 25 : ℝ) * Q / (c + 1 / 2)) * Real.exp (-c * x.val ^ 2) / |x.val| := by
  have hXpos : 0 < X := by linarith only [hX]
  have hm := normalized_model_uniform_log_bounds hν hνtwo hX D E hDE hDnorm
  let b : ℝ := c + 1 / 2
  let N : ℝ := (108 / 49 : ℝ) * Q
  let Cg : ℝ := (162 / 25 : ℝ) * Q / b
  let g : ℝ → ℝ := fun t => clamp D t * (clamp q t * clamp U t)
  have hb : 0 < b := by dsimp only [b]; linarith only [hc]
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hgcont : Continuous g := (clamp_continuous D).mul ((clamp_continuous q).mul (clamp_continuous U))
  have hpoint (t : ℝ) (ht : t ≤ -X) : ‖g t‖ ≤ N * density (ν - 1) b (-t) := by
    have htneg : t < 0 := by linarith only [ht, hXpos]
    have hdt := hm ⟨t, ht⟩
    have hut := hUcone ⟨t, ht⟩
    have hqt := hq ⟨t, ht⟩
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, clamp_apply D ht, clamp_apply U ht,
      clamp_apply q ht, abs_of_pos hdt.2.1, abs_of_pos hut.1]
    calc
      D ⟨t, ht⟩ * (|q ⟨t, ht⟩| * U ⟨t, ht⟩) ≤
          ((9 / 7 : ℝ) * weight ν t) *
            ((Q * Real.exp (-c * t ^ 2)) * ((12 / 7 : ℝ) * weight ν t)) :=
        mul_le_mul hdt.2.2.1
          (mul_le_mul hqt hut.2.2 hut.1.le (mul_nonneg hQ (Real.exp_pos _).le))
          (mul_nonneg (abs_nonneg _) hut.1.le)
          (mul_nonneg (by norm_num) (weight_pos ν htneg).le)
      _ = N * density (ν - 1) b (-t) := by
        rw [← WeberGaussianMass.model_square_gaussian ν c htneg]
        dsimp only [N]
        ring
  have hρ : IntegrableOn (fun t : ℝ => density (ν - 1) b (-t)) (Iic (-X)) :=
    WeberGaussianMass.negative_density_integrable (ν - 1) hb
      (by linarith only [hXpos] : -X < 0)
  have hg : IntegrableOn g (Iic (-X)) := by
    apply (hρ.const_mul N).mono' (hgcont.continuousOn.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact hpoint t ht
  have hDambient : Tendsto (fun t : ℝ => clamp D t / weight ν t) atBot (𝓝 (1 : ℝ)) :=
    PrivateWeberRawUniqueness.normalization_to_ambient D (weight ν) hDnorm
  have hUambient : Tendsto (fun t : ℝ => clamp U t / weight ν t) atBot (𝓝 (1 : ℝ)) :=
    PrivateWeberRawUniqueness.normalization_to_ambient U (weight ν) hUnorm
  have hwne : ∀ᶠ t : ℝ in atBot, weight ν t ≠ 0 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (weight_pos ν ht).ne'
  have hDzero := PrivateScalarRecessiveClassification.tendsto_zero_of_ratio_limit
    (clamp D) (weight ν) hwne (PrivateWeberRawUniqueness.weight_tendsto_zero ν) hDambient
  have hquot := PrivateScalarRecessiveClassification.ratio_limit_transfer
    (clamp U) (clamp D) (weight ν) hwne hUambient hDambient
  let p : ℝ → ℝ := fun t => t ^ 2 / 4 - ν / 2
  let f : ℝ → ℝ := fun t => clamp q t * clamp U t
  have hraw := LeftlineRawScalarRecoveryV1.raw_forced_flux_eq_cumulative
    p f (clamp U) (clamp V) (clamp D) (clamp E)
    (fun t ht => by rw [clamp_apply V ht]; exact (hUV ⟨t, ht⟩).1)
    (fun t ht => by
      have hd := (hUV ⟨t, ht⟩).2
      apply hd.congr_deriv
      dsimp only [p, f]
      rw [clamp_apply U ht, clamp_apply q ht]
      ring)
    (fun t ht => by rw [clamp_apply E ht]; exact (hDE ⟨t, ht⟩).1)
    (fun t ht => by rw [clamp_apply D ht]; exact (hDE ⟨t, ht⟩).2)
    (fun t ht => by rw [clamp_apply D ht]; exact (hm ⟨t, ht⟩).2.1)
    hDzero hquot hg hgcont.continuousOn
  refine ⟨hg, ?_⟩
  intro x
  have hxle : x.val ≤ -X := x.property
  have hxneg : x.val < 0 := by linarith only [hxle, hXpos]
  have hmd := hm x
  have hpu := hUcone x
  have hprodpos : 0 < D x * U x := mul_pos hmd.2.1 hpu.1
  have hflux : D x * V x - E x * U x = ∫ t : ℝ in Iic x.val, g t := by
    simpa only [clamp_apply D x.property, clamp_apply V x.property,
      clamp_apply E x.property, clamp_apply U x.property] using (hraw.1 x.val x.property).1
  have hH : |∫ t : ℝ in Iic x.val, g t| ≤ N * zeroth (ν - 1) b (-x.val) := by
    have hgx := hg.mono_set (Iic_subset_Iic.mpr x.property)
    have hmajor := (hρ.mono_set (Iic_subset_Iic.mpr x.property)).const_mul N
    have hi := (norm_integral_le_integral_norm (μ := volume.restrict (Iic x.val)) g).trans
      (integral_mono_ae hgx.norm hmajor (by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        exact hpoint t (ht.trans x.property)))
    simpa only [Real.norm_eq_abs, integral_const_mul,
      WeberGaussianMass.negative_density_integral] using hi
  have hνabs : |ν - 2| ≤ 2 := abs_le.mpr ⟨by linarith only [hν], by linarith only [hνtwo]⟩
  have hxsq : 16 ≤ x.val ^ 2 := by nlinarith only [hxle, hX, sq_nonneg (x.val + 4)]
  have hcut : |(ν - 1) - 1| ≤ b * (-x.val) ^ 2 := by
    have hbhalf : (1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith only [hc]
    rw [show ν - 1 - 1 = ν - 2 by ring, neg_sq]
    nlinarith only [hνabs, hxsq, mul_le_mul_of_nonneg_right hbhalf (sq_nonneg x.val)]
  have hmoment := (zeroth_bounds_of_cutoff (ν - 1) hb le_rfl le_rfl (neg_pos.mpr hxneg) hcut).2
  have hHbound : |∫ t : ℝ in Iic x.val, g t| ≤
      (N / b) * weight ν x.val ^ 2 * Real.exp (-c * x.val ^ 2) / |x.val| := by
    calc
      |∫ t : ℝ in Iic x.val, g t| ≤ N * (density ((ν - 1) - 1) b (-x.val) / b) :=
        hH.trans (mul_le_mul_of_nonneg_left hmoment hN)
      _ = _ := by
        rw [show ν - 1 - 1 = ν - 2 by ring,
          WeberGaussianMass.model_gaussian_tail_scale ν c hxneg]
        ring
  have hprodlo : (50 / 147 : ℝ) * weight ν x.val ^ 2 ≤ D x * U x := by
    calc
      (50 / 147 : ℝ) * weight ν x.val ^ 2 =
          ((5 / 7 : ℝ) * weight ν x.val) * ((10 / 21 : ℝ) * weight ν x.val) := by ring
      _ ≤ D x * U x := mul_le_mul hmd.1 hpu.2.1
        (mul_nonneg (by norm_num) (weight_pos ν hxneg).le) hmd.2.1.le
  have hlogeq : V x / U x - E x / D x =
      (D x * V x - E x * U x) / (D x * U x) := by
    field_simp [hmd.2.1.ne', hpu.1.ne']
  refine ⟨hflux, ?_⟩
  rw [hlogeq, hflux, abs_div, abs_of_pos hprodpos]
  apply (div_le_iff₀ hprodpos).2
  calc
    |∫ t : ℝ in Iic x.val, g t| ≤
        (N / b) * weight ν x.val ^ 2 * Real.exp (-c * x.val ^ 2) / |x.val| := hHbound
    _ = ((50 / 147 : ℝ) * weight ν x.val ^ 2) *
        (Cg * Real.exp (-c * x.val ^ 2) / |x.val|) := by dsimp only [N, Cg]; ring
    _ ≤ (D x * U x) * (Cg * Real.exp (-c * x.val ^ 2) / |x.val|) :=
      mul_le_mul_of_nonneg_right hprodlo (by positivity)
    _ = (((162 / 25 : ℝ) * Q / (c + 1 / 2)) * Real.exp (-c * x.val ^ 2) / |x.val|) *
        (D x * U x) := by dsimp only [Cg, b]; ring

private theorem exists_model_on_uniform_ray {ν X : ℝ}
    (hν : 0 < ν) (hνtwo : ν ≤ 2) (hX : 4 ≤ X) :
    ∃ D E : C(Iic (-X), ℝ),
      (∀ x : Iic (-X),
        HasDerivWithinAt (clamp D) (E x) (Iic (-X)) x.val ∧
        HasDerivWithinAt (clamp E) ((x.val ^ 2 / 4 - ν / 2) * D x) (Iic (-X)) x.val) ∧
      Tendsto (fun x : Iic (-X) => D x / weight ν x.val)
        (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)) := by
  have hb : |PrivateWeberVolterra.modelCoefficient ν| ≤ 4 := by
    have h := LeftlineModelRowsV1.abs_modelCoefficient_le hν
      (show ν ∈ Icc ν 2 from ⟨le_rfl, hνtwo⟩)
    norm_num only [LeftlineModelRowsV1.coefficientBound] at h
    linarith only [h]
  have hXone : 1 ≤ X := by linarith only [hX]
  have hXpos : 0 < X := by linarith only [hX]
  have hXsq : 16 ≤ X ^ 2 := by nlinarith only [hX, sq_nonneg (X - 4)]
  have hcut : 2 * ν ≤ X ^ 2 := by linarith only [hνtwo, hXsq]
  have hs : |PrivateWeberVolterra.modelCoefficient ν| / (2 * X ^ 2) ≤ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hXpos))).2
    linarith only [hb, hXsq]
  have ht : (8 * |PrivateWeberVolterra.modelCoefficient ν| / 7) / X ^ 2 ≤ (2 / 7 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hXpos)).2
    linarith only [hb, hXsq]
  obtain ⟨W, hW, hWnorm, _hWpos⟩ :=
    PrivateWeberConstructedState.exists_positive_normalized_raw_state_of_cutoff_bounds hν hXone hcut hs ht
  let D : C(Iic (-X), ℝ) := ⟨fun x => (W x).1, W.continuous.fst⟩
  let E : C(Iic (-X), ℝ) := ⟨fun x => (W x).2, W.continuous.snd⟩
  refine ⟨D, E, hW, ?_⟩
  apply hWnorm.congr
  intro x
  have hxle : x.val ≤ -X := x.property
  rw [PrivateWeberStateBounds.weight_eq_goal_normalizer ν
    (by linarith only [hxle, hXpos] : x.val < 0)]
  rfl

/-- One positive C and the literal cutoff4 precede ALL0<nu<=2 and all larger
X. The auxiliary model state is constructed from the true canonical
Volterra existence theorem. Actual perturbed jets, normalization, cone and
Gaussian q are the only analytic inputs; no model or slope premise is added. -/
theorem exists_uniform_normalized_perturbed_log_bound {c Q : ℝ}
    (hc : 0 < c) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 2 → ∀ X : ℝ, 4 ≤ X →
      ∀ U V q : C(Iic (-X), ℝ),
      (∀ x : Iic (-X),
        HasDerivWithinAt (clamp U) (V x) (Iic (-X)) x.val ∧
        HasDerivWithinAt (clamp V) ((x.val ^ 2 / 4 - ν / 2 + q x) * U x) (Iic (-X)) x.val) →
      Tendsto (fun x : Iic (-X) => U x / weight ν x.val)
        (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)) →
      (∀ x : Iic (-X), 0 < U x ∧
        (10 / 21 : ℝ) * weight ν x.val ≤ U x ∧ U x ≤ (12 / 7 : ℝ) * weight ν x.val) →
      (∀ x : Iic (-X), |q x| ≤ Q * Real.exp (-c * x.val ^ 2)) →
      ∀ x : Iic (-X),
        |V x / U x - (((ν - 1) / 2) / x.val - x.val / 2)| ≤ C / |x.val| ^ 3 := by
  let Cg : ℝ := (162 / 25 : ℝ) * Q / (c + 1 / 2)
  let C : ℝ := (72 / 5 : ℝ) + Cg / c
  have hb : 0 < c + 1 / 2 := by linarith only [hc]
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ν hν hνtwo X hX U V q hUV hUnorm hUcone hq
  obtain ⟨D, E, hDE, hDnorm⟩ := exists_model_on_uniform_ray hν hνtwo hX
  have hm := normalized_model_uniform_log_bounds hν hνtwo hX D E hDE hDnorm
  have hp := actual_perturbed_flux_log_correction hν hνtwo hX hc hQ D E U V q
    hDE hDnorm hUV hUnorm hUcone hq
  intro x
  have hxle : x.val ≤ -X := x.property
  have hxneg : x.val < 0 := by linarith only [hxle, hX]
  have hAbsorb := mul_le_mul_of_nonneg_left (gaussian_inverse_cube_bound hc hxneg.ne) hCg
  calc
    |V x / U x - (((ν - 1) / 2) / x.val - x.val / 2)| ≤
        |V x / U x - E x / D x| + |E x / D x - (((ν - 1) / 2) / x.val - x.val / 2)| :=
      abs_sub_le _ _ _
    _ ≤ Cg * Real.exp (-c * x.val ^ 2) / |x.val| + (72 / 5 : ℝ) / |x.val| ^ 3 :=
      add_le_add (hp.2 x).2 (hm x).2.2.2
    _ = Cg * (Real.exp (-c * x.val ^ 2) / |x.val|) + (72 / 5 : ℝ) / |x.val| ^ 3 := by ring
    _ ≤ Cg * ((1 / c) / |x.val| ^ 3) + (72 / 5 : ℝ) / |x.val| ^ 3 := add_le_add hAbsorb le_rfl
    _ = C / |x.val| ^ 3 := by dsimp only [C]; ring

/-- Exact physical scaling of a genuine velocity ratio retains the negative
coordinate sign and the factor1/(2k). A common lower k gives one uniform
physical cubic constant. This is algebra on actual state values, not an
ordinary derivative assertion for an off-ray extension. -/
theorem physical_log_slope_bound_of_scaled_values
    {klo k amp y U V C : ℝ} (hklo : 0 < klo) (hk : klo ≤ k)
    (hamp : 0 < amp) (hy : y < 0) (hU : 0 < U) (hC : 0 ≤ C)
    (hslope : |V / U - (((k - 1) / 2) / (Real.sqrt (2 * k) * y) -
      (Real.sqrt (2 * k) * y) / 2)| ≤ C / |Real.sqrt (2 * k) * y| ^ 3) :
    |(amp * Real.sqrt (2 * k) * V) / (amp * U) -
      (k * |y| - ((k - 1) / 2) / |y|)| ≤ (C / (2 * klo)) / |y| ^ 3 := by
  have hkpos := hklo.trans_le hk
  let scale : ℝ := Real.sqrt (2 * k)
  have hs : 0 < scale := Real.sqrt_pos.mpr (mul_pos (by norm_num) hkpos)
  have hsq : scale ^ 2 = 2 * k := Real.sq_sqrt (mul_nonneg (by norm_num) hkpos.le)
  have hratio : (amp * scale * V) / (amp * U) = scale * (V / U) := by
    field_simp [hamp.ne', hU.ne']
  have hcenter : scale * (((k - 1) / 2) / (scale * y) - (scale * y) / 2) =
      k * |y| - ((k - 1) / 2) / |y| := by
    rw [abs_of_neg hy]
    field_simp [hs.ne', hy.ne]
    nlinarith only [hsq]
  change |(amp * scale * V) / (amp * U) -
      (k * |y| - ((k - 1) / 2) / |y|)| ≤ _
  rw [hratio, ← hcenter, ← mul_sub, abs_mul, abs_of_pos hs]
  calc
    scale * |V / U - (((k - 1) / 2) / (scale * y) - (scale * y) / 2)| ≤
        scale * (C / |scale * y| ^ 3) := mul_le_mul_of_nonneg_left hslope hs.le
    _ = C / (scale ^ 2 * |y| ^ 3) := by
      rw [abs_mul, abs_of_pos hs, mul_pow]
      field_simp [hs.ne', (abs_pos.mpr hy.ne).ne']
    _ = (C / (2 * k)) / |y| ^ 3 := by rw [hsq]; ring
    _ ≤ (C / (2 * klo)) / |y| ^ 3 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hC (mul_pos (by norm_num) hklo)
          (mul_le_mul_of_nonneg_left hk (by norm_num))) (pow_nonneg (abs_nonneg y) 3)

end GiantVortex.LeftlineUniformScalarLogSlopeV1

end
