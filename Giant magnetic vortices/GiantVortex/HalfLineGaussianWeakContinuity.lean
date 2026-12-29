module

public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineUniformTailContinuity
public import GiantVortex.HalfLineGaussianDecay

/-! A uniform stronger Gaussian envelope and joint physical-jet continuity
imply continuity in every fixed weaker Gaussian norm. -/

noncomputable section
public section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.HalfLineGaussian

theorem weight_eq_rate_ratio {K c c' p : ℝ} (ha : -1 < K) (x : Ici K) :
    weight ha c p x = Real.exp (-(c-c')*((x:ℝ)^2-K^2))*weight ha c' p x := by
  change (1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2)) =
    Real.exp (-(c-c')*((x:ℝ)^2-K^2))*((1+(x:ℝ))^p*Real.exp (-c'*((x:ℝ)^2-K^2)))
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem quotient_bounds_weaker_rate {K c c' p : ℝ} (ha : -1 < K)
    (z : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p)) (x : Ici K) :
    |HalfLineC1.value z x / weight ha c' p x| ≤ ‖z‖*Real.exp (-(c-c')*((x:ℝ)^2-K^2)) ∧
    |HalfLineC1.velocity z x / derivativeWeight ha c' p x| ≤ ‖z‖*Real.exp (-(c-c')*((x:ℝ)^2-K^2)) := by
  have hw := weight_pos ha c p x
  have hv := weight_pos ha c' p x
  have hdw := derivativeWeight_pos ha c p x
  have hdv := derivativeWeight_pos ha c' p x
  constructor
  · rw [abs_div,abs_of_pos hv]
    apply (div_le_iff₀ hv).mpr
    have hh := HalfLineC1.norm_value_le z x
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw,weight_eq_rate_ratio (c' := c') ha x] at hh
    exact hh.trans_eq (by ring)
  · rw [abs_div,abs_of_pos hdv]
    apply (div_le_iff₀ hdv).mpr
    have hh := HalfLineC1.norm_velocity_le z x
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hdw] at hh
    change |HalfLineC1.velocity z x| ≤ ((1+(x:ℝ))*weight ha c p x)*‖z‖ at hh
    rw [weight_eq_rate_ratio (c' := c') ha x] at hh
    exact hh.trans_eq (by change _ = (‖z‖*_)*((1+(x:ℝ))*weight ha c' p x); ring)

set_option backward.isDefEq.respectTransparency false in
theorem continuous_in_weaker_rate {A : Type*} [TopologicalSpace A]
    {K c c' p M : ℝ} (ha : -1 < K) (hgap : c' < c)
    (z : A → HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p))
    (hn : ∀ a, ‖z a‖ ≤ M)
    (hv : Continuous (fun t : A × Ici K => HalfLineC1.value (z t.1) t.2))
    (hd : Continuous (fun t : A × Ici K => HalfLineC1.velocity (z t.1) t.2))
    (I : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) →L[ℝ]
      HalfLineC1.Jet K (weight ha c' p) (derivativeWeight ha c' p))
    (hI : ∀ u x, HalfLineC1.value (I u) x = HalfLineC1.value u x ∧
      HalfLineC1.velocity (I u) x = HalfLineC1.velocity u x) :
    Continuous (fun a => I (z a)) := by
  let f0 : A → Ici K →ᵇ ℝ := fun a => (I (z a)).val.fst
  let f1 : A → Ici K →ᵇ ℝ := fun a => (I (z a)).val.snd
  have he0 : ∀ a x, f0 a x = HalfLineC1.value (z a) x / weight ha c' p x := fun a x =>
    (HalfLineC1.value_div_weight (I (z a)) x (weight_pos ha c' p x).ne').symm.trans
      (congrArg (fun v => v / weight ha c' p x) (hI (z a) x).1)
  have he1 : ∀ a x, f1 a x = HalfLineC1.velocity (z a) x / derivativeWeight ha c' p x := fun a x =>
    (HalfLineC1.velocity_div_weight (I (z a)) x (derivativeWeight_pos ha c' p x).ne').symm.trans
      (congrArg (fun v => v / derivativeWeight ha c' p x) (hI (z a) x).2)
  have hj0 : Continuous (fun t : A × Ici K => f0 t.1 t.2) :=
    (hv.div ((weight ha c' p).continuous.comp continuous_snd)
      (fun t => (weight_pos ha c' p t.2).ne')).congr (fun t => (he0 t.1 t.2).symm)
  have hj1 : Continuous (fun t : A × Ici K => f1 t.1 t.2) :=
    (hd.div ((derivativeWeight ha c' p).continuous.comp continuous_snd)
      (fun t => (derivativeWeight_pos ha c' p t.2).ne')).congr (fun t => (he1 t.1 t.2).symm)
  have hlim : Tendsto (fun x : ℝ => M*Real.exp (-(c-c')*(x^2-K^2))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul,mul_zero] using
      (tendsto_weight_zero (sub_pos.mpr hgap) (le_refl (0:ℝ)) K).const_mul M
  have htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ a (x : Ici K), T ≤ (x:ℝ) →
      |f0 a x| < ε ∧ |f1 a x| < ε := by
    intro ε hε
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨T,?_⟩
    intro a x hx
    have hb := quotient_bounds_weaker_rate (c' := c') ha (z a) x
    have hM := mul_le_mul_of_nonneg_right (hn a) (Real.exp_pos (-(c-c')*((x:ℝ)^2-K^2))).le
    rw [he0,he1]
    exact ⟨(hb.1.trans hM).trans_lt (hT x hx),(hb.2.trans hM).trans_lt (hT x hx)⟩
  have hc0 := continuous_bcf_of_joint_and_uniform_tails f0 hj0 (fun ε hε =>
    let ⟨T,hT⟩ := htail ε hε
    ⟨T,fun a x hx => (hT a x hx).1⟩)
  have hc1 := continuous_bcf_of_joint_and_uniform_tails f1 hj1 (fun ε hε =>
    let ⟨T,hT⟩ := htail ε hε
    ⟨T,fun a x hx => (hT a x hx).2⟩)
  have hp : Continuous (fun a => (I (z a)).val) :=
    (WithLp.prod_continuous_toLp 1 _ _).comp (hc0.prodMk hc1)
  exact continuous_induced_rng.mpr hp

end GiantVortex.HalfLineGaussian
end
