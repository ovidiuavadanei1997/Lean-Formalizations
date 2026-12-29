module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import GiantVortex.PositiveRayContinuousLp
import GiantVortex.RadialDirectWeakIntervals
import GiantVortex.RadialDirectWeakL2

/-! Compactness of weighted derivatives and convergence of their primitives. -/

public section
open MeasureTheory Set Filter Topology
namespace GiantVortex.RadialDirect

private theorem weighted_square_eq {w : ℝ → ℝ} (hp : ∀ r ∈ Ioi (0 : ℝ), 0 < w r)
    (u : ℝ → ℝ) :
    (fun r => (Real.sqrt (w r) * u r) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => w r * u r ^ 2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [mul_pow, Real.sq_sqrt (hp r hr).le]

/-- Weak extraction after multiplying by the square root of the weight.
Division by this factor on compact intervals recovers the unweighted primitive. -/
theorem exists_subsequence_weighted_derivatives {w : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {L : ℝ}
    (hw : ContinuousOn w (Ioi 0)) (hp : ∀ r ∈ Ioi (0 : ℝ), 0 < w r)
    (hi : ∀ i, IntegrableOn (fun r => w r * (deriv (f i) r) ^ 2) (Ioi 0))
    (hl : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), w r * (deriv (f i) r) ^ 2) atTop (𝓝 L)) :
    ∃ d : ℝ → ℝ,
      (∀ A B : ℝ, 0 < A → A ≤ B → MemLp d 2 (volume.restrict (Icc A B))) ∧
      IntegrableOn (fun r => w r * d r ^ 2) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), w r * d r ^ 2) ≤ L ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ r ∈ Ioi (0 : ℝ),
        Tendsto (fun i => ∫ t in 1..r, deriv (f (σ i)) t) atTop (𝓝 (∫ t in 1..r, d t)) := by
  let u := fun i r => Real.sqrt (w r) * deriv (f i) r
  have hu (i : ℕ) : MemLp (u i) 2 (volume.restrict (Ioi 0)) := by
    have hm : AEStronglyMeasurable (u i) (volume.restrict (Ioi 0)) :=
      (hw.sqrt.aestronglyMeasurable measurableSet_Ioi).mul (aestronglyMeasurable_deriv _ _)
    exact (memLp_two_iff_integrable_sq hm).mpr
      ((hi i).integrable.congr (weighted_square_eq hp (deriv (f i))).symm)
  have hlim : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), (u i r) ^ 2) atTop (𝓝 L) :=
    hl.congr' (Eventually.of_forall fun i =>
      integral_congr_ae (weighted_square_eq hp (deriv (f i))).symm)
  obtain ⟨v, hv, hle, σ, hσ, hweak⟩ := exists_weak_subsequence_integral_sq_le hu hlim
  let k := fun r => (Real.sqrt (w r))⁻¹
  have hn (r) (hr : r ∈ Ioi (0 : ℝ)) : Real.sqrt (w r) ≠ 0 :=
    (Real.sqrt_pos.mpr (hp r hr)).ne'
  have hk : ContinuousOn k (Ioi 0) := hw.sqrt.inv₀ hn
  let d := fun r => k r * v r
  have he : (fun r => v r ^ 2) =ᵐ[volume.restrict (Ioi 0)] (fun r => w r * d r ^ 2) := by
    refine EventuallyEq.trans ?_ (weighted_square_eq hp d)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact congrArg (fun x : ℝ => x ^ 2) (mul_inv_cancel_left₀ (hn r hr) (v r)).symm
  refine ⟨d, ?_, hv.integrable_sq.congr he, (integral_congr_ae he).symm.trans_le hle,
    σ, hσ, ?_⟩
  · intro A B hA _
    have hs : Icc A B ⊆ Ioi (0 : ℝ) := fun _ hx => hA.trans_le hx.1
    exact RadialVariation.continuous_mul_memLp_two_Icc (hk.mono hs)
      (hv.mono_measure (Measure.restrict_mono hs le_rfl))
  intro r hr
  have ht := tendsto_intervalIntegral_mul_of_weak (u := fun i => u (σ i))
    (v := v) hweak hk zero_lt_one (show 0 < r from hr)
  apply ht.congr'
  filter_upwards with i
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 < t := (lt_min zero_lt_one (show 0 < r from hr)).trans_le ht.1
  exact inv_mul_cancel_left₀ (hn t ht') _

end GiantVortex.RadialDirect
end
