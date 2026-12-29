module

public import GiantVortex.LeftlineDampedMagneticGreenRowV1
public import GiantVortex.LeftlineDampedMagneticGaussianMassV1
public import GiantVortex.LeftlineCausalOperatorDecayV1

/-! The actual Gaussian-damped magnetic position operator. The explicit
cubic envelope supplies actual L1, row mass and parameter continuity. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineDampedMagneticOperatorV1

open WeberActualModelKernel DampedMagneticGreen CausalOperatorContinuity

/-- Literal damped magnetic Green integrals produce a continuous operator
family and an actual decaying output for every bounded continuous input. -/
theorem exists_damped_magnetic_operator {A : Type*} [MetricSpace A]
    {Y L U d : ℝ} (hY : 1 ≤ Y) (hL : 0 < L) (hU : 0 ≤ U) (hd : 0 < d)
    (h0 p : A → C(Iic (-Y), ℝ)) (k : A → ℝ)
    (hh0 : Continuous (fun z : A × Iic (-Y) => h0 z.1 z.2))
    (hpjoint : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (hp : ∀ a z, 0 < p a z) (hh0pos : ∀ a z, 0 ≤ h0 a z)
    (hkpos : ∀ a, 0 < k a) (hkupper : ∀ a, k a ≤ 2)
    (hupper : ∀ a (s : Ici Y), clamp (h0 a) (-(s : ℝ)) ≤
      U * (s : ℝ) ^ (k a) * exp (-(k a) * (s : ℝ) ^ 2))
    (hlower : ∀ a (r : Ici Y), L * (r : ℝ) ^ (k a - 2) *
      exp (-(k a) * (r : ℝ) ^ 2) ≤ clamp (p a) (-(r : ℝ))) :
    ∃ H : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ), Continuous H ∧
      (∀ a (F : Ici Y →ᵇ ℝ) (r : Ici Y), H a F r =
        ∫ t : ℝ in Ici 0, dampedMagneticRow hY (h0 a) (p a) (hp a) d r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
      (∀ a, ‖H a‖ ≤ (U / L) * PrivateGaussianMoments.zeroth 3 d Y) ∧
      (∀ a (F : Ici Y →ᵇ ℝ),
        Tendsto (fun r : ℝ => H a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) := by
  let K : A → Ici Y → Ici (0 : ℝ) → ℝ :=
    fun a r t => dampedMagneticRow hY (h0 a) (p a) (hp a) d r t
  have hKjoint := dampedMagneticRow_joint_continuous hY h0 p hp hh0 hpjoint d
  let w : ℝ → ℝ := fun t => (U / L) * (Y + t) ^ 3 * exp (-d * (Y + t) ^ 2)
  have hw := cubic_gaussian_integrable_and_mass (zero_lt_one.trans_le hY)
    (div_nonneg hU hL.le) hd
  have hbound : ∀ a (r : Ici Y) (t : Ici (0 : ℝ)), |K a r t| ≤ w t :=
    fun a r t => (dampedMagneticRow_nonneg_and_abs_le hY (hkpos a) (hkupper a)
      hL hU (h0 a) (p a) (hp a) (hh0pos a) (hupper a) (hlower a) d r t.property).2
  have hcausal : ∀ a (r : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (r : ℝ) - Y → K a r t = 0 :=
    fun a r t ht => dampedMagneticRow_zero_of_le hY (h0 a) (p a) (hp a) d r ht
  let H := causalOperator K hKjoint w hw.1 hbound
  refine ⟨H, continuous_causalOperator K hKjoint w hw.1 hbound hcausal,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro a
    have hmass : (∫ t : ℝ in Ici 0, |w t|) =
        (U / L) * PrivateGaussianMoments.zeroth 3 d Y := by
      apply (integral_congr_ae ?_).trans hw.2.2
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact abs_of_nonneg (hw.2.1 t ht)
    exact (norm_causalOperator_le K hKjoint w hw.1 hbound a).trans_eq hmass
  · exact fun a F => CausalOperatorDecay.causalOperator_tendsto_zero
      K hKjoint w hw.1 hbound hcausal a F

end GiantVortex.LeftlineDampedMagneticOperatorV1

end
