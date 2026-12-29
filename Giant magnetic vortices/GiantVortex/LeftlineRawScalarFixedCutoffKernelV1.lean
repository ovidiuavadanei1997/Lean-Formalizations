module

public import GiantVortex.LeftlineRawScalarFixedCutoffGaussianV1
public import GiantVortex.LeftlineScalarPrimitiveMomentProducerV1
public import GiantVortex.LeftlineScalarNestedKernelIdentityV1
public import GiantVortex.LeftlineDampedScalarReflectionV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-cutoff raw scalar kernel recovery with the SAME provided physical
coefficient q and the SAME provided reflected magnetic BCF. The explicit
numeric Gaussian cuts produce all forcing and outer integrability at Y;
no new cutoff, coefficient or normalization witness is selected. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineRawScalarFixedCutoffRecoveryV1

open WeberActualModelKernel PrivateGaussianMoments

/-- At the actual source cutoff Y, genuine magnetic BCF membership and the
provided source q produce raw scalar affine, kernel, and reflected-operator
identities for every finite A, including zero. All improper L1 is produced. -/
theorem raw_scalar_kernel_recovery_at_numeric_cutoff
    {alo ahi klo khi a k Y L B A C Q b : ℝ} (hklo : 0 < klo) (hY : 1 ≤ Y)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi)
    (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 < b)
    (D Dp pot coup p ψ ξ ξp q : C(Iic (-Y), ℝ))
    (u : Iic (-Y) →ᵇ ℝ) (v : Ici Y →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-Y), u y = v
      ⟨-y.val, by change Y ≤ -y.val; simpa only [neg_neg] using neg_le_neg y.property⟩)
    (hDjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp D) (Dp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp Dp) (pot y * D y) (Iic (-Y)) y.val)
    (hDzero : Tendsto (clamp D) atBot (𝓝 0))
    (hξjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ξp) (pot y * ξ y + coup y * ψ y) (Iic (-Y)) y.val)
    (hquot : Tendsto (fun y : Iic (-Y) => ξ y / D y)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A))
    (hψ : ∀ y : Iic (-Y), ψ y = p y * u y)
    (hLower : ∀ y : Iic (-Y), L * density a (k / 2) (-y.val) ≤ D y)
    (hEnvelope : ∀ y : Iic (-Y), |D y * coup y * p y| ≤ B * density (4 * a) (2 * k) (-y.val))
    (hqD : ∀ y : Iic (-Y), q y * D y = coup y * p y)
    (hq : ∀ y : Iic (-Y), |q y| ≤ Q * exp (-b * y.val ^ 2))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C) :
    let f := fun t : ℝ => clamp coup t * clamp ψ t
    let g := fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF u t
    let K := fun y : ℝ => ∫ t : ℝ in Iic y, kernel D y t * clamp q t * extendBCF u t
    (∀ y : Iic (-Y), 0 < D y) ∧
      IntegrableOn (fun t : ℝ => clamp D t * f t) (Iic (-Y)) ∧
      IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t * f t) (Iic (-Y)) ∧
      IntegrableOn g (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => inversePrimitive D (-Y) t * g t) (Iic (-Y)) ∧
      IntegrableOn (clamp q) (Iic (-Y)) ∧ Tendsto K atBot (𝓝 0) ∧
      (∀ y : Iic (-Y),
        IntegrableOn (fun t : ℝ => kernel D y.val t * clamp q t * extendBCF u t) (Iic y.val) ∧
        ξ y / D y = A + K y.val ∧ ξ y = A * D y + D y * K y.val) ∧
      ∀ (d : ℝ) (r : Ici Y),
        IntegrableOn (fun t : ℝ =>
          LeftlineDampedScalarRowV1.dampedScalarRow D q d r (projIci 0 t) *
            v (projIci Y (Y + t))) (Ici 0) ∧
        ξ ⟨-r.val, neg_le_neg r.property⟩ / D ⟨-r.val, neg_le_neg r.property⟩ = A +
          exp (-d * r.val ^ 2) * (∫ t : ℝ in Ici 0,
            LeftlineDampedScalarRowV1.dampedScalarRow D q d r (projIci 0 t) *
              v (projIci Y (Y + t))) := by
  have hRaw := raw_scalar_gaussian_recovery_at_numeric_cutoff hklo hY hcut1 hcut2 ha hk hL hB
    D Dp pot coup p ψ ξ ξp u hDjets hDzero hξjets hquot hψ hLower hEnvelope
  have hDpos : ∀ y : Iic (-Y), 0 < D y := by
    intro y
    have hy : y.val ≤ -Y := y.property
    have hx : 0 < -y.val := by linarith only [hy, hY]
    exact (mul_pos hL (density_pos a (k / 2) hx)).trans_le (hLower y)
  let f : ℝ → ℝ := fun t => clamp coup t * clamp ψ t
  let g : ℝ → ℝ := fun t => clamp D t ^ 2 * clamp q t * WeberActualModelKernel.extendBCF u t
  let J : ℝ → ℝ := fun y => ∫ s : ℝ in Iic y, (clamp D s ^ 2)⁻¹ *
    ∫ t : ℝ in Iic s, clamp D t * f t
  let K : ℝ → ℝ := fun y => ∫ t : ℝ in Iic y, kernel D y t * clamp q t *
    WeberActualModelKernel.extendBCF u t
  have hgEq : ∀ t ∈ Iic (-Y), g t = clamp D t * f t := by
    intro t ht
    change clamp D t ^ 2 * clamp q t * WeberActualModelKernel.extendBCF u t =
      clamp D t * (clamp coup t * clamp ψ t)
    rw [clamp_apply D ht, clamp_apply q ht, clamp_apply coup ht, clamp_apply ψ ht, hψ ⟨t, ht⟩]
    simp only [WeberActualModelKernel.extendBCF, min_eq_left ht]
    calc
      D ⟨t, ht⟩ ^ 2 * q ⟨t, ht⟩ * u ⟨t, ht⟩ =
          (q ⟨t, ht⟩ * D ⟨t, ht⟩) * D ⟨t, ht⟩ * u ⟨t, ht⟩ := by ring
      _ = (coup ⟨t, ht⟩ * p ⟨t, ht⟩) * D ⟨t, ht⟩ * u ⟨t, ht⟩ := by rw [hqD ⟨t, ht⟩]
      _ = D ⟨t, ht⟩ * (coup ⟨t, ht⟩ * (p ⟨t, ht⟩ * u ⟨t, ht⟩)) := by ring
  have hg : IntegrableOn g (Iic (-Y)) := hRaw.1.congr_fun (fun t ht => (hgEq t ht).symm) measurableSet_Iic
  have hgC : ContinuousOn g (Iic (-Y)) := by
    exact (((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul
      (WeberActualModelKernel.extendBCF_continuous u) |>.continuousOn
  have hCumulative : ∀ s ∈ Iic (-Y), (∫ t : ℝ in Iic s, g t) =
      ∫ t : ℝ in Iic s, clamp D t * f t := by
    intro s hs
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    exact hgEq t (le_trans ht hs)
  have hOuter : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, g t) (Iic (-Y)) := by
    apply hRaw.2.1.congr_fun _ measurableSet_Iic
    intro s hs
    change (clamp D s ^ 2)⁻¹ * (∫ t : ℝ in Iic s, clamp D t * f t) =
      (clamp D s ^ 2)⁻¹ * (∫ t : ℝ in Iic s, g t)
    rw [hCumulative s hs]
  have hqR : ∀ t : ℝ, t ≤ -Y → |clamp q t| ≤ Q * exp (-b * t ^ 2) := by
    intro t ht
    rw [clamp_apply q ht]
    exact hq ⟨t, ht⟩
  have hProduced := LeftlineScalarPrimitiveMomentProducerV1.actual_primitive_product_and_kernel_rows_integrable
    hC hb D q hDpos hK hqR u
  have hKJ : ∀ y ∈ Iic (-Y), K y = J y := by
    intro y hy
    have hNested := LeftlineScalarNestedKernelIdentityV1.scalar_kernel_eq_nested_integral
      D hDpos g hg hgC hProduced.2.1 hOuter hy
    calc
      K y = ∫ t : ℝ in Iic y, kernel D y t * (clamp D t ^ 2)⁻¹ * g t := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        dsimp only [g]
        have hne : clamp D t ≠ 0 := (clamp_pos D hDpos t).ne'
        field_simp [hne]
      _ = ∫ s : ℝ in Iic y, (clamp D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, g t := hNested.2
      _ = J y := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro s hs
        change (clamp D s ^ 2)⁻¹ * (∫ t : ℝ in Iic s, g t) =
          (clamp D s ^ 2)⁻¹ * (∫ t : ℝ in Iic s, clamp D t * f t)
        rw [hCumulative s (le_trans hs hy)]
  have hKzero : Tendsto K atBot (𝓝 0) := by
    apply hRaw.2.2.1.congr'
    filter_upwards [eventually_le_atBot (-Y)] with y hy
    exact (hKJ y hy).symm
  refine ⟨hDpos, hRaw.1, hRaw.2.1, hg, hProduced.2.1, hProduced.1, hKzero, ?_, ?_⟩
  · intro y
    have hr := hRaw.2.2.2 y
    refine ⟨hProduced.2.2 y.val y.property, ?_, ?_⟩
    · change ξ y / D y = A + K y.val
      rw [hKJ y.val y.property]
      exact hr.1
    · change ξ y = A * D y + D y * K y.val
      rw [hKJ y.val y.property]
      exact hr.2.1
  · intro d r
    have hRef := LeftlineDampedScalarReflectionV1.damped_scalar_integral_extract_output_gaussian
      hC D q hDpos hK hProduced.1 v u hreflect d r
    refine ⟨hRef.1, ?_⟩
    rw [hRef.2]
    have hr := (hRaw.2.2.2 ⟨-r.val, neg_le_neg r.property⟩).1
    change ξ ⟨-r.val, neg_le_neg r.property⟩ / D ⟨-r.val, neg_le_neg r.property⟩ = A + J (-r.val) at hr
    rw [← hKJ (-r.val) (neg_le_neg r.property)] at hr
    exact hr

end GiantVortex.LeftlineRawScalarFixedCutoffRecoveryV1

end
