module

public import GiantVortex.LeftlineDampedScalarRowV1
public import GiantVortex.LeftlineCausalOperatorDecayV1

/-! The actual Gaussian-extracted scalar response operator. Joint row
continuity, actual L1, mass, norm continuity and output decay are all produced
from the explicit pointwise kernel and Gaussian coefficient estimates. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineDampedScalarOperatorV1

open WeberActualModelKernel LeftlineDampedScalarRowV1 CausalOperatorContinuity

/-- The actual damped scalar row produces a continuous family of bounded
linear operators, with its literal integral formula, genuine small-tail norm
and actual zero trace for every bounded continuous input. -/
theorem exists_damped_scalar_operator {A : Type*} [MetricSpace A]
    {Y C Q d : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hd : 0 < d)
    (D q : A → C(Iic (-Y), ℝ))
    (hD : Continuous (fun p : A × Iic (-Y) => D p.1 p.2))
    (hq : Continuous (fun p : A × Iic (-Y) => q p.1 p.2))
    (hpos : ∀ a x, 0 < D a x)
    (hK : ∀ a x t, x ≤ -Y → t ≤ -Y → kernel (D a) x t ≤ C)
    (hGaussian : ∀ a (s : Ici Y), |clamp (q a) (-(s : ℝ))| ≤
      Q * exp (-(2 * d) * (s : ℝ) ^ 2)) :
    ∃ L : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ), Continuous L ∧
      (∀ a (F : Ici Y →ᵇ ℝ) (r : Ici Y), L a F r =
        ∫ t : ℝ in Ici 0, dampedScalarRow (D a) (q a) d r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
      (∀ a, ‖L a‖ ≤ C * Q * PrivateGaussianMoments.zeroth 0 d Y) ∧
      (∀ a (F : Ici Y →ᵇ ℝ),
        Tendsto (fun r : ℝ => L a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) := by
  let K : A → Ici Y → Ici (0 : ℝ) → ℝ :=
    fun a r t => dampedScalarRow (D a) (q a) d r t
  have hKjoint := dampedScalarRow_joint_continuous D q hD hq hpos d
  let w : ℝ → ℝ := fun t => C * Q * exp (-d * (Y + t) ^ 2)
  have hw := gaussian_integrable_and_mass (zero_lt_one.trans_le hY) (mul_nonneg hC hQ) hd
  have hbound : ∀ a (r : Ici Y) (t : Ici (0 : ℝ)), |K a r t| ≤ w t :=
    fun a r t => dampedScalarRow_abs_le hY hC hQ hd.le
      (D a) (q a) (hK a) (hGaussian a) r t.property
  have hcausal : ∀ a (r : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (r : ℝ) - Y → K a r t = 0 :=
    fun a r t ht => dampedScalarRow_zero_of_le (D a) (q a) d r ht
  let L := causalOperator K hKjoint w hw.1 hbound
  refine ⟨L, continuous_causalOperator K hKjoint w hw.1 hbound hcausal,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro a
    have hmass : (∫ t : ℝ in Ici 0, |w t|) =
        C * Q * PrivateGaussianMoments.zeroth 0 d Y := by
      rw [show (fun t : ℝ => |w t|) = w from
        funext (fun t => abs_of_nonneg (hw.2.1 t))]
      exact hw.2.2
    exact (norm_causalOperator_le K hKjoint w hw.1 hbound a).trans_eq hmass
  · exact fun a F => CausalOperatorDecay.causalOperator_tendsto_zero
      K hKjoint w hw.1 hbound hcausal a F

end GiantVortex.LeftlineDampedScalarOperatorV1

end
