module

public import GiantVortex.LeftlineModelPositionFamilyV1
public import GiantVortex.LeftlineODEVelocityContinuityV1
public import GiantVortex.ReflectedWeberNormalizationExplicit
public import GiantVortex.PrivateWeberRawUniqueness
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Jointly continuous normalized Weber jets on a common positive ray. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in
theorem exists_jointly_continuous_normalized_weber_frames {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      ∃ d dp : Icc m M → ℝ → ℝ,
        Continuous (fun t : Icc m M × ℝ => d t.1 t.2) ∧
        Continuous (fun t : Icc m M × ℝ => dp t.1 t.2) ∧
        (∀ ν x, 0 < d ν x) ∧
        ∀ ν : Icc m M,
          d ν K = 1 ∧ Tendsto (d ν) atTop (𝓝 0) ∧
          ∀ x ∈ Ici K, 0 < d ν x ∧ HasDerivAt (d ν) (dp ν x) x ∧
            HasDerivAt (dp ν) (((ν:ℝ)^2*x^2-(ν:ℝ)^2)*d ν x) x := by
  obtain ⟨Y,hY,hcut,hsmall,_hsourcecut⟩ :=
    LeftlineModelFixedPointFamilyV1.exists_common_model_cutoff m M hm hmM
  obtain ⟨D,hDc,hD⟩ :=
    LeftlineModelPositionFamilyV1.exists_jointly_continuous_normalized_model_positions
      hm hmM hY hcut hsmall
  choose E hE using fun ν => (hD ν).1
  let f : Icc m M → C(Iic (-Y),ℝ) := fun ν =>
    ⟨fun x => ((x:ℝ)^2/4-(ν:ℝ)/2)*D ν x,
      ((continuous_subtype_val.pow 2).div_const 4 |>.sub continuous_const).mul (D ν).continuous⟩
  have hfc : Continuous (fun t : Icc m M × Iic (-Y) => f t.1 t.2) :=
    ((((continuous_subtype_val.comp continuous_snd).pow 2).div_const 4).sub
      ((continuous_subtype_val.comp continuous_fst).div_const 2)).mul hDc
  have hEc : Continuous (fun t : Icc m M × Iic (-Y) => E t.1 t.2) :=
    LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous D E f hDc hfc
      (fun ν x => (hE ν x).1) (fun ν x => (hE ν x).2)
  let F := fun ν => WeberActualModelKernel.clamp (D ν)
  let G := fun ν => WeberActualModelKernel.clamp (E ν)
  have hFc : Continuous (fun t : Icc m M × ℝ => F t.1 t.2) :=
    ActualKernelParameterContinuity.clamp_family_joint_continuous D hDc
  have hGc : Continuous (fun t : Icc m M × ℝ => G t.1 t.2) :=
    ActualKernelParameterContinuity.clamp_family_joint_continuous E hEc
  have hFpos : ∀ ν : Icc m M, ∀ x, 0 < F ν x := by
    intro ν x
    change 0 < D ν ⟨min x (-Y),min_le_right _ _⟩
    exact (hD ν).2.2 _ |>.1
  have hFlim : ∀ ν : Icc m M, Tendsto (F ν) atBot (𝓝 0) := by
    intro ν
    have hamb := PrivateWeberRawUniqueness.normalization_to_ambient
      (D ν) (PrivateWeberModelKernel.weight ν) (hD ν).2.1
    have hweight : ∀ᶠ x : ℝ in atBot, PrivateWeberModelKernel.weight ν x ≠ 0 := by
      filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
      exact (PrivateWeberModelKernel.weight_pos ν hx).ne'
    exact PrivateScalarRecessiveClassification.tendsto_zero_of_ratio_limit
      (F ν) (PrivateWeberModelKernel.weight ν) hweight
      (PrivateWeberRawUniqueness.weight_tendsto_zero ν) hamb
  let σ : Icc m M → ℝ := fun ν => Real.sqrt (2*(ν:ℝ))
  have hσ : ∀ ν, 0 < σ ν := fun ν => Real.sqrt_pos.mpr (mul_pos (by norm_num) (hm.trans_le ν.property.1))
  have hσc : Continuous σ := Real.continuous_sqrt.comp (continuous_subtype_val.const_mul 2)
  have hsm : 0 < Real.sqrt (2*m) := Real.sqrt_pos.mpr (by positivity)
  let K₀ := max 1 ((Y+1)/Real.sqrt (2*m))
  refine ⟨K₀,le_max_left _ _,?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hcutK : ∀ ν, -(σ ν)*K < -Y := by
    intro ν
    have hbase : (Y+1)/Real.sqrt (2*m) ≤ K := (le_max_right _ _).trans hK
    have hsmin : Real.sqrt (2*m) ≤ σ ν :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ν.property.1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right hsmin (zero_le_one.trans hK1)
    have hcutbase := (div_le_iff₀ hsm).mp hbase
    nlinarith only [hmul,hcutbase]
  let d : Icc m M → ℝ → ℝ := fun ν x => F ν (-σ ν*x)/F ν (-σ ν*K)
  let dp : Icc m M → ℝ → ℝ := fun ν x => -σ ν*G ν (-σ ν*x)/F ν (-σ ν*K)
  have hden : ∀ ν, F ν (-σ ν*K) ≠ 0 := fun ν => (hFpos ν _).ne'
  have hinput : Continuous (fun t : Icc m M × ℝ => (t.1,-σ t.1*t.2)) :=
    continuous_fst.prodMk (((hσc.comp continuous_fst).neg).mul
      continuous_snd)
  have hdenC : Continuous (fun t : Icc m M × ℝ => F t.1 (-σ t.1*K)) :=
    hFc.comp (continuous_fst.prodMk ((hσc.comp continuous_fst).neg.mul_const K))
  refine ⟨d,dp,(hFc.comp hinput).div hdenC (fun t => hden t.1),
    (((hσc.comp continuous_fst).neg).mul (hGc.comp hinput)).div hdenC (fun t => hden t.1),fun ν x => div_pos (hFpos ν _) (hFpos ν _),?_⟩
  intro ν
  have hjets : ∀ x ∈ Iio (-Y), HasDerivAt (F ν) (G ν x) x ∧
      HasDerivAt (G ν) ((x^2/4-(ν:ℝ)/2)*F ν x) x := by
    intro x hx
    have hh := hE ν ⟨x,hx.le⟩
    have hdx := hh.1.hasDerivAt (Iic_mem_nhds hx)
    have hdp := hh.2.hasDerivAt (Iic_mem_nhds hx)
    constructor
    · change HasDerivAt (fun t => D ν ⟨min t (-Y),min_le_right _ _⟩)
        (E ν ⟨min x (-Y),min_le_right _ _⟩) x
      simpa only [min_eq_left hx.le] using hdx
    · change HasDerivAt (fun t => E ν ⟨min t (-Y),min_le_right _ _⟩)
        ((x^2/4-(ν:ℝ)/2)*D ν ⟨min x (-Y),min_le_right _ _⟩) x
      simpa only [min_eq_left hx.le] using hdp
  have hscale : σ ν^2=2*(ν:ℝ) := Real.sq_sqrt (mul_nonneg (by norm_num) (hm.le.trans ν.property.1))
  have hh := reflected_weber_normalization_explicit (hσ ν) hscale (hcutK ν)
    (hFc.comp (continuous_const.prodMk continuous_id))
    (hGc.comp (continuous_const.prodMk continuous_id))
    (fun x hx => (hjets x hx).1) (fun x hx => (hjets x hx).2)
    (fun x _ => hFpos ν x) (hFlim ν)
  exact ⟨hh.2.2.1,hh.2.2.2.1,fun x hx => ⟨(hh.2.2.2.2 x hx).1,
    (hh.2.2.2.2 x hx).2.1,(hh.2.2.2.2 x hx).2.2.1⟩⟩

end GiantVortex
end
