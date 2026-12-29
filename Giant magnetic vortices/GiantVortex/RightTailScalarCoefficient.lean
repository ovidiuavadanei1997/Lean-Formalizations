module

public import GiantVortex.RightTailScalarSharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual fixed-ray coefficient formula, convergence and positivity for a
scalar forced equation. Absolute convergence is proved solely from forcing. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.RightTailScalarCoefficient

/-- Faster forcing makes its growing weighted integrand absolutely integrable.
No coefficient, limit, or integral-existence assumption occurs here. -/
theorem weighted_forcing_integrable {Y mu k F : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hF : 0 ≤ F) (hf : ContinuousOn f (Ici Y))
    (hb : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y)) :
    IntegrableOn (fun y : ℝ => Real.exp (mu * y) * f y) (Ici Y) := by
  have he : Continuous (fun y : ℝ => Real.exp (mu * y)) := by fun_prop
  apply RightTailDerivativeLimit.integrableOn_of_exp_bound hk hF (he.continuousOn.mul hf)
  intro y hy
  dsimp only [Pi.mul_apply]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (mu * y) * |f y| ≤
        Real.exp (mu * y) * (F * Real.exp (-(mu + k) * y)) :=
      mul_le_mul_of_nonneg_left (hb y hy) (Real.exp_pos _).le
    _ = F * Real.exp (-k * y) := by
      calc
        _ = F * (Real.exp (mu * y) * Real.exp (-(mu + k) * y)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The actual weighted limit, together with the already proved defect decay,
obeys the fixed-ray integral identity. This is a conditional FTC identity;
`exists_coefficient_formula` below produces the limit from the equation. -/
theorem formula_of_weighted_limit {Y mu k F D A : ℝ} {x v f : ℝ → ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hF : 0 ≤ F)
    (hx : ContinuousOn x (Ici Y)) (hv : ContinuousOn v (Ici Y))
    (hf : ContinuousOn f (Ici Y))
    (hdx : ∀ y : ℝ, Y < y → HasDerivAt x (v y) y)
    (hdv : ∀ y : ℝ, Y < y → HasDerivAt v (mu ^ 2 * x y + f y) y)
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y))
    (hdefect : ∀ y ∈ Ici Y, |v y + mu * x y| ≤ D * Real.exp (-(mu + k) * y))
    (hlim : Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A)) :
    A = Real.exp (mu * Y) * (mu * x Y - v Y) / (2 * mu) -
      (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) := by
  let u : ℝ → ℝ := fun y => Real.exp (mu * y) * x y
  let g : ℝ → ℝ := fun y => Real.exp (mu * y) * (v y + mu * x y)
  let q : ℝ → ℝ := fun y => Real.exp (mu * y) * (mu * x y - v y) / (2 * mu)
  let j : ℝ → ℝ := fun y => Real.exp (mu * y) * f y
  have hden : 2 * mu ≠ 0 := ne_of_gt (mul_pos (by norm_num) hmu)
  have hgzero : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y : ℝ => D * Real.exp (-k * y))
    · filter_upwards [eventually_ge_atTop Y] with y hy
      change ‖Real.exp (mu * y) * (v y + mu * x y)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (mu * y) * |v y + mu * x y| ≤
            Real.exp (mu * y) * (D * Real.exp (-(mu + k) * y)) :=
          mul_le_mul_of_nonneg_left (hdefect y hy) (Real.exp_pos _).le
        _ = D * Real.exp (-k * y) := by
          calc
            _ = D * (Real.exp (mu * y) * Real.exp (-(mu + k) * y)) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · have he : Tendsto (fun y : ℝ => Real.exp (-k * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
      simpa only [mul_zero] using he.const_mul D
  have hqid (y : ℝ) : q y = u y - g y / (2 * mu) := by
    dsimp only [q, u, g]
    field_simp [hden]
    ring
  have hqzero : Tendsto q atTop (𝓝 A) := by
    change Tendsto u atTop (𝓝 A) at hlim
    change Tendsto (fun y => q y) atTop (𝓝 A)
    simp_rw [hqid]
    simpa only [zero_div, sub_zero] using hlim.sub (hgzero.div_const (2 * mu))
  have he : Continuous (fun y : ℝ => Real.exp (mu * y)) := by fun_prop
  have hqc : ContinuousOn q (Ici Y) :=
    (he.continuousOn.mul ((continuousOn_const.mul hx).sub hv)).div_const (2 * mu)
  have hqd (y : ℝ) (hy : Y < y) : HasDerivAt q (-(1 / (2 * mu)) * j y) y := by
    have hE : HasDerivAt (fun t : ℝ => Real.exp (mu * t))
        (Real.exp (mu * y) * mu) y := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul mu).exp
    apply ((hE.mul (((hdx y hy).const_mul mu).sub (hdv y hy))).div_const (2 * mu)).congr_deriv
    dsimp only [j, Pi.sub_apply, Pi.mul_apply]
    ring
  have hj := weighted_forcing_integrable hk hF hf hforcing
  have hqdint : IntegrableOn (fun y => -(1 / (2 * mu)) * j y) (Ici Y) :=
    hj.const_mul (-(1 / (2 * mu)))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hqc Y le_rfl)
    (fun y hy => hqd y hy) (hqdint.mono_set Ioi_subset_Ici_self) hqzero
  rw [← integral_Ici_eq_integral_Ioi, integral_const_mul] at hFTC
  dsimp only [q, j] at hFTC
  linarith only [hFTC]

/-- A coefficient and its fixed-ray formula are produced from the actual ODE,
coarse boundedness and the forcing gap. This is the well-definedness theorem. -/
theorem exists_coefficient_formula {Y mu k F B : ℝ} {x v f : ℝ → ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hx : ContinuousOn x (Ici Y)) (hv : ContinuousOn v (Ici Y))
    (hf : ContinuousOn f (Ici Y))
    (hdx : ∀ y : ℝ, Y < y → HasDerivAt x (v y) y)
    (hdv : ∀ y : ℝ, Y < y → HasDerivAt v (mu ^ 2 * x y + f y) y)
    (hcoarse : ∀ y ∈ Ici Y, |v y + mu * x y| ≤ B)
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y)) :
    ∃ A : ℝ, Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A) ∧
      IntegrableOn (fun y : ℝ => Real.exp (mu * y) * f y) (Ici Y) ∧
      A = Real.exp (mu * Y) * (mu * x Y - v Y) / (2 * mu) -
        (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) := by
  obtain ⟨A, hl, hb⟩ := RightTailScalarSharp.exists_sharp_limit hmu hk hF hB
    hx hv hf hdx hdv hcoarse hforcing
  refine ⟨A, hl, weighted_forcing_integrable hk hF hf hforcing, ?_⟩
  apply formula_of_weighted_limit hmu hk hF hx hv hf hdx hdv hforcing (D := F / (2 * mu + k)) ?_ hl
  intro y hy
  have hz := (hb y hy).1
  convert hz using 1
  ring

/-- A positive finite-point stable coordinate and nonpositive forcing force
strict positivity of the actual coefficient. Positivity is not inferred merely
from a nonnegative limit. -/
theorem positive_of_formula {Y mu A : ℝ} {x v f : ℝ → ℝ}
    (hmu : 0 < mu) (hxY : 0 < x Y) (hvY : v Y < 0)
    (hf : ∀ y ∈ Ici Y, f y ≤ 0)
    (hformula : A = Real.exp (mu * Y) * (mu * x Y - v Y) / (2 * mu) -
      (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y)) :
    0 < A := by
  have hfinite : 0 < Real.exp (mu * Y) * (mu * x Y - v Y) / (2 * mu) := by
    apply div_pos
    · exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hvY.trans (mul_pos hmu hxY)))
    · exact mul_pos (by norm_num) hmu
  have hint : (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ici
    intro y hy
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hf y hy)
  have hterm : (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hint
  rw [hformula]
  exact sub_pos.mpr (hterm.trans_lt hfinite)

/-- The scalar ODE, forcing gap and source signs produce one strictly positive
actual coefficient, its convergent formula, and all value/velocity remainders.
No coefficient, limit, or sharper decay conclusion is among the hypotheses. -/
theorem exists_positive_sharp_coefficient {Y mu k F B : ℝ} {x v f : ℝ → ℝ}
    (hmu : 0 < mu) (hk : 0 < k) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hx : ContinuousOn x (Ici Y)) (hv : ContinuousOn v (Ici Y))
    (hf : ContinuousOn f (Ici Y))
    (hdx : ∀ y : ℝ, Y < y → HasDerivAt x (v y) y)
    (hdv : ∀ y : ℝ, Y < y → HasDerivAt v (mu ^ 2 * x y + f y) y)
    (hcoarse : ∀ y ∈ Ici Y, |v y + mu * x y| ≤ B)
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y))
    (hxY : 0 < x Y) (hvY : v Y < 0) (hfnonpos : ∀ y ∈ Ici Y, f y ≤ 0) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A) ∧
      IntegrableOn (fun y : ℝ => Real.exp (mu * y) * f y) (Ici Y) ∧
      A = Real.exp (mu * Y) * (mu * x Y - v Y) / (2 * mu) -
        (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) ∧
      ∀ y : ℝ, Y ≤ y →
        |v y + mu * x y| ≤ F * Real.exp (-(mu + k) * y) / (2 * mu + k) ∧
        |Real.exp (mu * y) * x y - A| ≤
          (F / (2 * mu + k)) * Real.exp (-k * y) / k ∧
        |x y - A * Real.exp (-mu * y)| ≤
          (F / (2 * mu + k) / k) * Real.exp (-(mu + k) * y) ∧
        |v y + mu * A * Real.exp (-mu * y)| ≤
          (F / (2 * mu + k) + mu * (F / (2 * mu + k) / k)) *
            Real.exp (-(mu + k) * y) := by
  obtain ⟨A, hl, hb⟩ := RightTailScalarSharp.exists_sharp_limit hmu hk hF hB
    hx hv hf hdx hdv hcoarse hforcing
  have hdefect (y : ℝ) (hy : y ∈ Ici Y) :
      |v y + mu * x y| ≤ (F / (2 * mu + k)) * Real.exp (-(mu + k) * y) := by
    convert (hb y hy).1 using 1
    ring
  have hformula := formula_of_weighted_limit hmu hk hF hx hv hf hdx hdv
    hforcing hdefect hl
  exact ⟨A, positive_of_formula hmu hxY hvY hfnonpos hformula, hl,
    weighted_forcing_integrable hk hF hf hforcing, hformula, hb⟩

end GiantVortex.RightTailScalarCoefficient

end
