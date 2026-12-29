module

public import GiantVortex.RightTailDerivativeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic scalar sharp asymptotics from the actual forced equation and a
bounded unstable coordinate. These helpers do not certify a source profile. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.RightTailScalarSharp

/-- A second-order scalar equation with bounded unstable coordinate and a
forcing gap produces its own weighted limit. Both additive remainders retain
exactly the supplied gap `k`; no coefficient or convergence is assumed. -/
theorem exists_sharp_limit {Y mu k F B : ℝ} {x v f : ℝ → ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hx : ContinuousOn x (Ici Y)) (hv : ContinuousOn v (Ici Y))
    (hf : ContinuousOn f (Ici Y))
    (hdx : ∀ y : ℝ, Y < y → HasDerivAt x (v y) y)
    (hdv : ∀ y : ℝ, Y < y → HasDerivAt v (mu ^ 2 * x y + f y) y)
    (hcoarse : ∀ y ∈ Ici Y, |v y + mu * x y| ≤ B)
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y)) :
    ∃ A : ℝ, Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A) ∧
      ∀ y : ℝ, Y ≤ y →
        |v y + mu * x y| ≤ F * Real.exp (-(mu + k) * y) / (2 * mu + k) ∧
        |Real.exp (mu * y) * x y - A| ≤
          (F / (2 * mu + k)) * Real.exp (-k * y) / k ∧
        |x y - A * Real.exp (-mu * y)| ≤
          (F / (2 * mu + k) / k) * Real.exp (-(mu + k) * y) ∧
        |v y + mu * A * Real.exp (-mu * y)| ≤
          (F / (2 * mu + k) + mu * (F / (2 * mu + k) / k)) *
            Real.exp (-(mu + k) * y) := by
  let z : ℝ → ℝ := fun y => v y + mu * x y
  let u : ℝ → ℝ := fun y => Real.exp (mu * y) * x y
  let g : ℝ → ℝ := fun y => Real.exp (mu * y) * z y
  let D : ℝ := F / (2 * mu + k)
  have hden : 0 < 2 * mu + k := by linarith only [hmu, hk]
  have hD : 0 ≤ D := div_nonneg hF hden.le
  have hz : ContinuousOn z (Ici Y) := hv.add (continuousOn_const.mul hx)
  have hdz (y : ℝ) (hy : Y < y) : HasDerivAt z (mu * z y + f y) y := by
    exact ((hdv y hy).add ((hdx y hy).const_mul mu)).congr_deriv (by dsimp only [z]; ring)
  have hzbound (y : ℝ) (hy : Y ≤ y) :
      |z y| ≤ D * Real.exp (-(mu + k) * y) := by
    have heq := (CoarseLPScalarVOC.unstable_variation_of_constants hmu
      (add_pos hmu hk) hF hB hz hf hforcing hcoarse hdz y hy).2
    have hb := (CoarseLPScalar.unstable_response_bounds hmu
      (add_pos hmu hk) hF hf hforcing y hy).2
    dsimp only at hb
    rw [← heq] at hb
    convert hb using 1
    dsimp only [D]
    ring
  have he : Continuous (fun y : ℝ => Real.exp (mu * y)) := by fun_prop
  have hu : ContinuousOn u (Ici Y) := he.continuousOn.mul hx
  have hg : ContinuousOn g (Ici Y) := he.continuousOn.mul hz
  have hdu (y : ℝ) (hy : Y < y) : HasDerivAt u (g y) y := by
    have hdE : HasDerivAt (fun t : ℝ => Real.exp (mu * t))
        (Real.exp (mu * y) * mu) y := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul mu).exp
    exact (hdE.mul (hdx y hy)).congr_deriv (by dsimp only [g, z]; ring)
  have hgbound (y : ℝ) (hy : y ∈ Ici Y) : |g y| ≤ D * Real.exp (-k * y) := by
    dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (mu * y) * |z y| ≤
          Real.exp (mu * y) * (D * Real.exp (-(mu + k) * y)) :=
        mul_le_mul_of_nonneg_left (hzbound y hy) (Real.exp_pos _).le
      _ = D * Real.exp (-k * y) := by
        calc
          _ = D * (Real.exp (mu * y) * Real.exp (-(mu + k) * y)) := by ring
          _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
  obtain ⟨A, hlim, hrem⟩ := RightTailDerivativeLimit.exists_limit_of_derivative_exp_bound
    hk hD hu hg hdu hgbound
  refine ⟨A, hlim, ?_⟩
  intro y hy
  have hr := hrem y hy
  have hprod : Real.exp (-mu * y) * Real.exp (mu * y) = 1 := by
    rw [← Real.exp_add, show -mu * y + mu * y = 0 by ring, Real.exp_zero]
  have hxid : x y - A * Real.exp (-mu * y) = Real.exp (-mu * y) * (u y - A) := by
    dsimp only [u]
    calc
      _ = (Real.exp (-mu * y) * Real.exp (mu * y)) * x y - A * Real.exp (-mu * y) := by rw [hprod, one_mul]
      _ = _ := by ring
  have hxrem : |x y - A * Real.exp (-mu * y)| ≤
      (D / k) * Real.exp (-(mu + k) * y) := by
    rw [hxid, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-mu * y) * |u y - A| ≤
          Real.exp (-mu * y) * (D * Real.exp (-k * y) / k) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
      _ = (D / k) * Real.exp (-(mu + k) * y) := by
        rw [show -(mu + k) * y = -mu * y + -k * y by ring, Real.exp_add]
        ring
  refine ⟨?_, hr, hxrem, ?_⟩
  · have hb := hzbound y hy
    change |z y| ≤ _
    convert hb using 1
    dsimp only [D]
    ring
  · have hid : v y + mu * A * Real.exp (-mu * y) =
        z y - mu * (x y - A * Real.exp (-mu * y)) := by dsimp only [z]; ring
    rw [hid]
    calc
      |z y - mu * (x y - A * Real.exp (-mu * y))| ≤
          |z y| + mu * |x y - A * Real.exp (-mu * y)| := by
        simpa only [abs_mul, abs_of_pos hmu] using
          abs_sub (z y) (mu * (x y - A * Real.exp (-mu * y)))
      _ ≤ D * Real.exp (-(mu + k) * y) + mu * ((D / k) * Real.exp (-(mu + k) * y)) :=
        add_le_add (hzbound y hy) (mul_le_mul_of_nonneg_left hxrem hmu.le)
      _ = _ := by dsimp only [D]; ring

end GiantVortex.RightTailScalarSharp

end
