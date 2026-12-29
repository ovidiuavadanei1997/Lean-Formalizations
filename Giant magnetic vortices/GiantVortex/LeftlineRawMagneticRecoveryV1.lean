module

public import GiantVortex.LeftlineGreenFubiniPrivateV1
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recover the literal magnetic Green integral from actual compatible jets

The hypotheses are genuine integrability, two compatible within-ray derivative
identities, and the two independent left traces. In the source application the
velocity is the actual derivative of the raw Jacobi magnetic component. This
ordinary helper assumes neither weighted magnetic membership nor a Volterra
identity, and imposes no zero-total-mass condition on the forcing.

Ordinary derivatives are extracted only strictly inside the ray; endpoint
continuity and endpoint jets retain their within-ray meanings.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineRawMagneticRecoveryV1

/-- A genuine improper FTC recovery on a closed left ray. The endpoint only
requires the supplied within-ray jet; the left trace removes the constant. -/
theorem eq_integral_Iic_of_hasDerivWithinAt_of_tendsto_zero
    {b : ℝ} {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic b))
    (hd : ∀ y : ℝ, y ≤ b → HasDerivWithinAt f (g y) (Iic b) y)
    (hlim : Tendsto f atBot (𝓝 0)) :
    ∀ y : ℝ, y ≤ b → f y = ∫ t : ℝ in Iic y, g t := by
  intro y hy
  have hc : ContinuousWithinAt f (Iic y) y :=
    (hd y hy).continuousWithinAt.mono (Iic_subset_Iic.mpr hy)
  have hderiv : ∀ t ∈ Iio y, HasDerivAt f (g t) t := by
    intro t ht
    exact (hd t (ht.le.trans hy)).hasDerivAt
      (Iic_mem_nhds (ht.trans_le hy))
  have hi := integral_Iic_of_hasDerivAt_of_tendsto hc hderiv
    (hg.mono_set (Iic_subset_Iic.mpr hy)) hlim
  simpa only [sub_zero] using hi.symm

/-- Both literal raw magnetic identities follow from the actual second-order
equation and BOTH left traces, after Fubini supplies actual L1 of the velocity.
This recovery direction needs only the actual moments and supplied jets; the
source application's forcing continuity is not an extra premise here. -/
theorem raw_magnetic_eq_green
    {b : ℝ} {h ψ v : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    (hψ : ∀ y : ℝ, y ≤ b → HasDerivWithinAt ψ (v y) (Iic b) y)
    (hv : ∀ y : ℝ, y ≤ b → HasDerivWithinAt v (h y) (Iic b) y)
    (hψlim : Tendsto ψ atBot (𝓝 0))
    (hvlim : Tendsto v atBot (𝓝 0)) :
    ∀ y : ℝ, y ≤ b →
      v y = (∫ t : ℝ in Iic y, h t) ∧
      ψ y = (∫ t : ℝ in Iic y, (y - t) * h t) := by
  have hvrep := eq_integral_Iic_of_hasDerivWithinAt_of_tendsto_zero hh hv hvlim
  have hvL1 : IntegrableOn v (Iic b) := by
    apply (LeftlineMagneticGreenFubini.cumulative_integrableOn hh hth).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    exact (hvrep y hy).symm
  have hψrep := eq_integral_Iic_of_hasDerivWithinAt_of_tendsto_zero hvL1 hψ hψlim
  intro y hy
  refine ⟨hvrep y hy, ?_⟩
  rw [hψrep y hy,
    LeftlineMagneticGreenFubini.green_eq_integral_cumulative hh hth hy]
  apply setIntegral_congr_fun measurableSet_Iic
  intro s hs
  exact hvrep s (hs.trans hy)

end GiantVortex.LeftlineRawMagneticRecoveryV1

end
