module

public import GiantVortex.CoarseLPScalar
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint-safe variation of constants for actual closed-ray states.
Only interior derivatives are needed. The unstable terminal term is proved
to vanish from the supplied boundedness, not assumed as a boundary identity. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.CoarseLPScalarVOC

/-- Integrating-factor FTC on the original closed interval, with no derivative
assumption at either endpoint. Lambda may be any real number. -/
theorem finite_variation_of_constants {Y y lambda : ℝ} {f g : ℝ → ℝ}
    (hy : Y ≤ y) (hf : ContinuousOn f (Ici Y))
    (hg : ContinuousOn g (Ici Y))
    (hdf : ∀ t : ℝ, Y < t → HasDerivAt f (lambda * f t + g t) t) :
    IntervalIntegrable (fun s => Real.exp (lambda * (y - s)) * g s) volume Y y ∧
    f y = Real.exp (lambda * (y - Y)) * f Y +
      ∫ s in Y..y, Real.exp (lambda * (y - s)) * g s := by
  have hsub : Icc Y y ⊆ Ici Y := fun _ hs => hs.1
  have he : Continuous (fun s : ℝ => Real.exp (lambda * (y - s))) := by fun_prop
  have hi : IntervalIntegrable (fun s => Real.exp (lambda * (y - s)) * g s) volume Y y :=
    ContinuousOn.intervalIntegrable_of_Icc hy (he.continuousOn.mul (hg.mono hsub))
  have hd (s : ℝ) (hs : s ∈ Ioo Y y) :
      HasDerivAt (fun t => Real.exp (lambda * (y - t)) * f t)
        (Real.exp (lambda * (y - s)) * g s) s := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (lambda * (y - t)))
        (Real.exp (lambda * (y - s)) * (-lambda)) s := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
        (((hasDerivAt_const s y).sub (hasDerivAt_id s)).const_mul lambda).exp
    exact (hE.mul (hdf s hs.1)).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    (he.continuousOn.mul (hf.mono hsub)) hd hi
  simp only [Pi.mul_apply, sub_self, mul_zero, Real.exp_zero, one_mul] at hFTC
  exact ⟨hi, by linarith only [hFTC]⟩

/-- A bounded unstable coordinate satisfies the true negative tail formula.
Continuity and the forcing envelope produce absolute convergence. Boundedness
and m>0 produce the integrating-factor terminal limit, including at y=Y. -/
theorem unstable_variation_of_constants {Y m gamma M B : ℝ} {f g : ℝ → ℝ}
    (hm : 0 < m) (hgamma : 0 < gamma) (hM : 0 ≤ M) (_hB : 0 ≤ B)
    (hf : ContinuousOn f (Ici Y)) (hg : ContinuousOn g (Ici Y))
    (hgb : ∀ s ∈ Ici Y, |g s| ≤ M * Real.exp (-gamma * s))
    (hfb : ∀ s ∈ Ici Y, |f s| ≤ B)
    (hdf : ∀ t : ℝ, Y < t → HasDerivAt f (m * f t + g t) t)
    (y : ℝ) (hy : Y ≤ y) :
    IntegrableOn (fun s : ℝ => Real.exp (-m * (s - y)) * g s) (Ici y) ∧
    f y = -(∫ s : ℝ in Ici y, Real.exp (-m * (s - y)) * g s) := by
  have hi := (CoarseLPScalar.unstable_response_bounds hm hgamma hM hg hgb y hy).1
  let F : ℝ → ℝ := fun s => Real.exp (-m * (s - y)) * f s
  have he : Continuous (fun s : ℝ => Real.exp (-m * (s - y))) := by fun_prop
  have hc : ContinuousOn F (Ici y) :=
    he.continuousOn.mul (hf.mono (Ici_subset_Ici.mpr hy))
  have hd (s : ℝ) (hs : s ∈ Ioi y) :
      HasDerivAt F (Real.exp (-m * (s - y)) * g s) s := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-m * (t - y)))
        (Real.exp (-m * (s - y)) * (-m)) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).sub_const y).const_mul (-m)).exp
    exact (hE.mul (hdf s (hy.trans_lt hs))).congr_deriv (by ring)
  have hmajor : Tendsto (fun s : ℝ => B * Real.exp (-m * (s - y))) atTop (𝓝 0) := by
    have hExp : Tendsto (fun s : ℝ => Real.exp (-m * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))
    have h := hExp.const_mul (B * Real.exp (m * y))
    convert h using 1
    · ext s
      rw [show -m * (s - y) = m * y + -m * s by ring, Real.exp_add]
      ring
    · simp only [mul_zero]
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s : ℝ => B * Real.exp (-m * (s - y)))
    · filter_upwards [eventually_ge_atTop Y] with s hs
      change ‖Real.exp (-m * (s - y)) * f s‖ ≤ B * Real.exp (-m * (s - y))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hfb s hs) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · exact hmajor
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hc y le_rfl) hd
    (hi.mono_set Ioi_subset_Ici_self) hlim
  rw [← integral_Ici_eq_integral_Ioi] at hFTC
  simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul, zero_sub] at hFTC
  exact ⟨hi, by linarith only [hFTC]⟩

end GiantVortex.CoarseLPScalarVOC

end
