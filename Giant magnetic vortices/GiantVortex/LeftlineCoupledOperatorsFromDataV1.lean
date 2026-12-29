module

public import GiantVortex.LeftlineDampedScalarOperatorV1
public import GiantVortex.LeftlineDampedMagneticOperatorV1
public import GiantVortex.LeftlineUniformOutputTailBCFV1
public import GiantVortex.PrivateGaussianMomentsBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All three actual coupled operators on one common tail. Numerical
Gaussian tail inequalities give their small norms; joint actual profiles
and true uniform tails produce every required norm continuity statement. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineCoupledOperatorsFromDataV1

open WeberActualModelKernel ActualKernelParameterContinuity
open LeftlineDampedScalarRowV1 DampedMagneticGreen

/-- Actual common-tail scalar and magnetic data produce all three literal
coupled operator families with their small norms. No operator or BCF family,
norm continuity, fixed point or response jet is supplied as a premise. -/
theorem exists_actual_coupled_operator_families
    {A : Type*} [MetricSpace A] [CompactSpace A]
    {Y C Q δ L U B : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hδ : 0 < δ) (hL : 0 < L) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (D q h0 p σ : A → C(Iic (-Y), ℝ)) (k : A → ℝ)
    (hDjoint : Continuous (fun z : A × Iic (-Y) => D z.1 z.2))
    (hqjoint : Continuous (fun z : A × Iic (-Y) => q z.1 z.2))
    (hh0joint : Continuous (fun z : A × Iic (-Y) => h0 z.1 z.2))
    (hpjoint : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (hσjoint : Continuous (fun z : A × Iic (-Y) => σ z.1 z.2))
    (hDpos : ∀ a z, 0 < D a z) (hp : ∀ a z, 0 < p a z)
    (hh0pos : ∀ a z, 0 ≤ h0 a z)
    (hkpos : ∀ a, 0 < k a) (hkupper : ∀ a, k a ≤ 2)
    (hK : ∀ a x t, x ≤ -Y → t ≤ -Y → kernel (D a) x t ≤ C)
    (hqGaussian : ∀ a (s : Ici Y), |clamp (q a) (-(s : ℝ))| ≤
      Q * exp (-(2 * δ) * (s : ℝ) ^ 2))
    (hh0upper : ∀ a (s : Ici Y), clamp (h0 a) (-(s : ℝ)) ≤
      U * (s : ℝ) ^ (k a) * exp (-(k a) * (s : ℝ) ^ 2))
    (hplower : ∀ a (r : Ici Y), L * (r : ℝ) ^ (k a - 2) *
      exp (-(k a) * (r : ℝ) ^ 2) ≤ clamp (p a) (-(r : ℝ)))
    (hσGaussian : ∀ a (r : Ici Y),
      |clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)| ≤ B * exp (-δ * (r : ℝ) ^ 2))
    (hScalarMass : C * Q * PrivateGaussianMoments.zeroth 0 δ Y ≤ (1 / 4 : ℝ))
    (hMagneticMass : (U / L) * PrivateGaussianMoments.zeroth 3 δ Y ≤ (1 / 4 : ℝ))
    (hMultiplierTail : B * exp (-δ * Y ^ 2) ≤ (1 / 4 : ℝ)) :
    ∃ S H M : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ),
      Continuous S ∧ Continuous H ∧ Continuous M ∧
      (∀ a, ‖S a‖ ≤ (1 / 4 : ℝ) ∧ ‖H a‖ ≤ (1 / 4 : ℝ) ∧ ‖M a‖ ≤ (1 / 4 : ℝ)) ∧
      (∀ a (F : Ici Y →ᵇ ℝ) (r : Ici Y),
        S a F r = (∫ t : ℝ in Ici 0, dampedScalarRow (D a) (q a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        H a F r = (∫ t : ℝ in Ici 0, dampedMagneticRow hY (h0 a) (p a) (hp a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        M a F r = (clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)) * F r) ∧
      (∀ a (F : Ici Y →ᵇ ℝ),
        Tendsto (fun r : ℝ => H a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) := by
  obtain ⟨S, hScont, hSform, hSnorm, _⟩ :=
    LeftlineDampedScalarOperatorV1.exists_damped_scalar_operator hY hC hQ hδ
      D q hDjoint hqjoint hDpos hK hqGaussian
  obtain ⟨H, hHcont, hHform, hHnorm, hHzero⟩ :=
    LeftlineDampedMagneticOperatorV1.exists_damped_magnetic_operator hY hL hU hδ
      h0 p k hh0joint hpjoint hp hh0pos hkpos hkupper hh0upper hplower
  let Fσ : A → Ici Y → ℝ := fun a r => clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)
  have hr : Continuous (fun z : A × Ici Y => (z.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have hFσ : Continuous (fun z : A × Ici Y => Fσ z.1 z.2) :=
    ((clamp_family_joint_continuous σ hσjoint).comp (continuous_fst.prodMk hr.neg)).mul
      ((continuous_const.mul (hr.pow 2)).rexp)
  have htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ (a : A) (r : Ici Y), R ≤ (r : ℝ) → |Fσ a r| ≤ ε := by
    have hlim : Tendsto (fun x : ℝ => B * exp (-δ * x ^ 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [PrivateGaussianMoments.density, rpow_zero, one_mul, mul_zero] using
        (PrivateGaussianMoments.density_tendsto_zero 0 hδ).const_mul B
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    exact ⟨R, fun a r hrR => (hσGaussian a r).trans (hR r hrR).le⟩
  obtain ⟨Gσ, hGσform, _hGσcont, M, hMcont, hMform, hMnorm⟩ :=
    UniformOutputTailBCF.exists_continuous_bcf_and_multiplier_family Fσ hFσ htail
  have hGσnorm (a : A) : ‖Gσ a‖ ≤ (1 / 4 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro r
    rw [Real.norm_eq_abs, hGσform a r]
    have hsq : Y ^ 2 ≤ (r : ℝ) ^ 2 :=
      (sq_le_sq₀ (zero_le_one.trans hY) (zero_le_one.trans (hY.trans r.property))).2 r.property
    have he : exp (-δ * (r : ℝ) ^ 2) ≤ exp (-δ * Y ^ 2) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hδ.le))
    exact (hσGaussian a r).trans
      ((mul_le_mul_of_nonneg_left he hB).trans hMultiplierTail)
  refine ⟨S, H, M, hScont, hHcont, hMcont, ?_, ?_, hHzero⟩
  · intro a
    exact ⟨(hSnorm a).trans hScalarMass, (hHnorm a).trans hMagneticMass,
      (hMnorm a).trans (hGσnorm a)⟩
  · intro a F r
    exact ⟨hSform a F r, hHform a F r, hMform a F r⟩

end GiantVortex.LeftlineCoupledOperatorsFromDataV1

end
