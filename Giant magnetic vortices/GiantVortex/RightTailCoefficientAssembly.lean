module

public import GiantVortex.RightTailScalarCoefficient
public import GiantVortex.RightTailJetPropagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic coefficient assembly from actual scalar equations. Conditional
family adapters consume actual weighted limits; they produce sharper bounds. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCoefficientAssembly

/-- An actual coarse first-jet envelope bounds the unstable coordinate. -/
theorem unstable_coordinate_bounded {x : ℝ → ℝ} {Y mu c C : ℝ}
    (hY : 0 ≤ Y) (hmu : 0 < mu) (hc : 0 < c) (hC : 0 ≤ C)
    (hbase : ∀ y ≥ Y, |x y| + |deriv x y| ≤ C * Real.exp (-c * y)) :
    ∀ y ∈ Ici Y, |deriv x y + mu * x y| ≤ (1 + mu) * C := by
  intro y hy
  have he : Real.exp (-c * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (hY.trans hy))
  have hb : |x y| + |deriv x y| ≤ C :=
    (hbase y hy).trans ((mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C))
  have hz := abs_add_le (deriv x y) (mu * x y)
  rw [abs_mul, abs_of_pos hmu] at hz
  nlinarith only [hz, hb, abs_nonneg (x y), abs_nonneg (deriv x y), hmu]

/-- Actual scalar data produce a unique strictly positive weighted limit.
No coefficient or sharper state estimate is assumed. -/
theorem existsUnique_positive_limit_of_coarse_data {x f : ℝ → ℝ} {Y mu c C k F : ℝ}
    (hY : 0 ≤ Y) (hmu : 0 < mu) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : 0 < k) (hF : 0 ≤ F) (hx : ContDiff ℝ 2 x)
    (hf : ContinuousOn f (Ici Y))
    (hode : ∀ y : ℝ, Y < y → deriv (deriv x) y = mu ^ 2 * x y + f y)
    (hbase : ∀ y ≥ Y, |x y| + |deriv x y| ≤ C * Real.exp (-c * y))
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y))
    (hxY : 0 < x Y) (hdY : deriv x Y < 0)
    (hfnonpos : ∀ y ∈ Ici Y, f y ≤ 0) :
    ∃! A : ℝ, 0 < A ∧ Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A) := by
  have hxd := hx.differentiable (by norm_num)
  obtain ⟨A, hA, hl, _⟩ := RightTailScalarCoefficient.exists_positive_sharp_coefficient
    hmu hk hF (mul_nonneg (by linarith only [hmu]) hC)
    hx.continuous.continuousOn (hx.continuous_deriv (by norm_num)).continuousOn hf
    (fun y _ => (hxd y).hasDerivAt)
    (fun y hy => (hx.differentiable_deriv_two y).hasDerivAt.congr_deriv (hode y hy))
    (unstable_coordinate_bounded hY hmu hc hC hbase) hforcing hxY hdY hfnonpos
  exact ⟨A, ⟨hA, hl⟩, fun B hB => tendsto_nhds_unique hB.2 hl⟩

/-- Actual coarse scalar data give the convergent fixed-ray formula for the
same previously produced weighted limit. -/
theorem fixed_ray_formula_of_coarse_data_and_limit {x f : ℝ → ℝ} {Y mu c C k F A : ℝ}
    (hY : 0 ≤ Y) (hmu : 0 < mu) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : 0 < k) (hF : 0 ≤ F) (hx : ContDiff ℝ 2 x)
    (hf : ContinuousOn f (Ici Y))
    (hode : ∀ y : ℝ, Y < y → deriv (deriv x) y = mu ^ 2 * x y + f y)
    (hbase : ∀ y ≥ Y, |x y| + |deriv x y| ≤ C * Real.exp (-c * y))
    (hforcing : ∀ y ∈ Ici Y, |f y| ≤ F * Real.exp (-(mu + k) * y))
    (hlim : Tendsto (fun y : ℝ => Real.exp (mu * y) * x y) atTop (𝓝 A)) :
    MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (mu * y) * f y) (Ici Y) ∧
      A = Real.exp (mu * Y) * (mu * x Y - deriv x Y) / (2 * mu) -
        (1 / (2 * mu)) * (∫ y : ℝ in Ici Y, Real.exp (mu * y) * f y) := by
  have hxd := hx.differentiable (by norm_num)
  obtain ⟨B, hBl, hi, hformula⟩ := RightTailScalarCoefficient.exists_coefficient_formula
    hmu hk hF (mul_nonneg (by linarith only [hmu]) hC)
    hx.continuous.continuousOn (hx.continuous_deriv (by norm_num)).continuousOn hf
    (fun y _ => (hxd y).hasDerivAt)
    (fun y hy => (hx.differentiable_deriv_two y).hasDerivAt.congr_deriv (hode y hy))
    (unstable_coordinate_bounded hY hmu hc hC hbase) hforcing
  have heq : B = A := tendsto_nhds_unique hBl hlim
  exact ⟨hi, heq ▸ hformula⟩

/-- Uniform forcing and mass margins give a common sharp first-jet remainder
bound for a previously produced family of actual weighted limits. -/
theorem exists_uniform_additive_first_jet_of_limits {I : Type*}
    (x f : I → ℝ → ℝ) (mu A : I → ℝ) {Y c C k F lower upper : ℝ}
    (hY : 0 ≤ Y) (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 < k) (hF : 0 ≤ F)
    (hlower : 0 < lower) (hupper : 1 ≤ upper)
    (hmu : ∀ i, lower ≤ mu i ∧ mu i ≤ upper)
    (hx : ∀ i, ContDiff ℝ 2 (x i)) (hf : ∀ i, ContinuousOn (f i) (Ici Y))
    (hode : ∀ i, ∀ y : ℝ, Y < y → deriv (deriv (x i)) y = mu i ^ 2 * x i y + f i y)
    (hbase : ∀ i, ∀ y ≥ Y, |x i y| + |deriv (x i) y| ≤ C * Real.exp (-c * y))
    (hforcing : ∀ i, ∀ y ∈ Ici Y, |f i y| ≤ F * Real.exp (-(mu i + k) * y))
    (hlim : ∀ i, Tendsto (fun y : ℝ => Real.exp (mu i * y) * x i y) atTop (𝓝 (A i))) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, ∀ y ≥ Y,
      |x i y - A i * Real.exp (-mu i * y)| +
        |deriv (x i) y + mu i * A i * Real.exp (-mu i * y)| ≤
          D * Real.exp (-(mu i + k) * y) := by
  let d : ℝ := F / lower
  let D : ℝ := d + (1 + upper) * (d / k) + 1
  have hd : 0 ≤ d := div_nonneg hF hlower.le
  have hD : 0 < D := by dsimp only [D];positivity
  refine ⟨D, hD, ?_⟩
  intro i y hy
  have hm : 0 < mu i := hlower.trans_le (hmu i).1
  have hxd := (hx i).differentiable (by norm_num)
  obtain ⟨B, hBlim, hb⟩ := RightTailScalarSharp.exists_sharp_limit hm hk hF
    (mul_nonneg (by linarith only [hm]) hC)
    (hx i).continuous.continuousOn ((hx i).continuous_deriv (by norm_num)).continuousOn (hf i)
    (fun t _ => (hxd t).hasDerivAt)
    (fun t ht => ((hx i).differentiable_deriv_two t).hasDerivAt.congr_deriv (hode i t ht))
    (unstable_coordinate_bounded hY hm hc hC (hbase i)) (hforcing i)
  have heq : B = A i := tendsto_nhds_unique hBlim (hlim i)
  subst B
  have hden : lower ≤ 2 * mu i + k := by linarith only [(hmu i).1, hm, hk]
  have hquot : F / (2 * mu i + k) ≤ d := div_le_div_of_nonneg_left hF hlower hden
  have hquotk : F / (2 * mu i + k) / k ≤ d / k := div_le_div_of_nonneg_right hquot hk.le
  have hdercoef : F / (2 * mu i + k) + mu i * (F / (2 * mu i + k) / k) ≤ d + upper * (d / k) :=
    add_le_add hquot ((mul_le_mul_of_nonneg_left hquotk hm.le).trans
      (mul_le_mul_of_nonneg_right (hmu i).2 (div_nonneg hd hk.le)))
  have hb0 := (hb y hy).2.2.1
  have hb1 := (hb y hy).2.2.2
  calc
    _ ≤ (F / (2 * mu i + k) / k) * Real.exp (-(mu i + k) * y) +
        (F / (2 * mu i + k) + mu i * (F / (2 * mu i + k) / k)) * Real.exp (-(mu i + k) * y) := add_le_add hb0 hb1
    _ ≤ (d / k) * Real.exp (-(mu i + k) * y) + (d + upper * (d / k)) * Real.exp (-(mu i + k) * y) :=
      add_le_add (mul_le_mul_of_nonneg_right hquotk (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hdercoef (Real.exp_pos _).le)
    _ ≤ D * Real.exp (-(mu i + k) * y) := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      dsimp only [D]
      linarith

/-- The literal additive remainder has its actual derivative and preserves the
forced scalar equation. -/
theorem remainder_differential {x f : ℝ → ℝ} {mu A : ℝ}
    (hx : ContDiff ℝ ∞ x)
    (hode : deriv (deriv x) = fun y => mu ^ 2 * x y + f y) :
    let w : ℝ → ℝ := fun y => x y - A * Real.exp (-mu * y)
    ContDiff ℝ ∞ w ∧
      deriv w = (fun y => deriv x y + mu * A * Real.exp (-mu * y)) ∧
      deriv (deriv w) = (fun y => mu ^ 2 * w y + f y) := by
  let w : ℝ → ℝ := fun y => x y - A * Real.exp (-mu * y)
  have he (y : ℝ) : HasDerivAt (fun t : ℝ => A * Real.exp (-mu * t))
      (-mu * A * Real.exp (-mu * y)) y := by
    have h := ((((hasDerivAt_id y).const_mul (-mu)).exp).const_mul A)
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  have hwd : deriv w = fun y => deriv x y + mu * A * Real.exp (-mu * y) := by
    funext y
    exact (((hx.differentiable (by simp) y).hasDerivAt.sub (he y)).congr_deriv (by ring)).deriv
  refine ⟨hx.sub (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))), hwd, ?_⟩
  rw [hwd]
  funext y
  have hx2 : ContDiff ℝ 2 x := hx.of_le (by norm_num)
  have h := ((hx2.differentiable_deriv_two y).hasDerivAt.add ((he y).const_mul mu)).deriv
  have hterm : (fun t => mu * (A * Real.exp (-mu * t))) =
      (fun t => mu * A * Real.exp (-mu * t)) := by funext t;ring
  rw [hterm] at h
  change deriv (fun t => deriv x t + mu * A * Real.exp (-mu * t)) y = _ at h
  rw [h]
  change deriv (deriv x) y + mu * (-mu * A * Real.exp (-mu * y)) = _
  rw [hode]
  dsimp only [w]
  ring

/-- The same forcing gap propagates to all additive remainder jets for the
same already produced actual limit family. No sharper state bound is assumed. -/
theorem exists_uniform_additive_jets_of_limits {I : Type*}
    (x f : I → ℝ → ℝ) (mu A : I → ℝ) {Y c C k lower upper : ℝ}
    (hY : 0 ≤ Y) (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 < k)
    (hlower : 0 < lower) (hupper : 1 ≤ upper)
    (hmu : ∀ i, lower ≤ mu i ∧ mu i ≤ upper)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hode : ∀ i, deriv (deriv (x i)) = fun y => mu i ^ 2 * x i y + f i y)
    (hbase : ∀ i, ∀ y ≥ Y, |x i y| + |deriv (x i) y| ≤ C * Real.exp (-c * y))
    (hforcing : ∀ j : ℕ, ∃ F : ℝ, 0 < F ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ F * Real.exp (-(mu i + k) * y))
    (hlim : ∀ i, Tendsto (fun y : ℝ => Real.exp (mu i * y) * x i y) atTop (𝓝 (A i))) :
    ∀ j : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => x i t - A i * Real.exp (-mu i * t)) y| ≤
        D * Real.exp (-(mu i + k) * y) := by
  let w : I → ℝ → ℝ := fun i t => x i t - A i * Real.exp (-mu i * t)
  have hw (i : I) := remainder_differential (A := A i) (hx i) (hode i)
  obtain ⟨F, hF, hfb⟩ := hforcing 0
  have hfirst := exists_uniform_additive_first_jet_of_limits x f mu A hY hc hC hk hF.le
    hlower hupper hmu (fun i => (hx i).of_le (by norm_num))
    (fun i => (hf i).continuous.continuousOn) (fun i y _ => congrFun (hode i) y) hbase
    (fun i y hy => by simpa only [iteratedDeriv_zero] using hfb i y hy) hlim
  have hcoeff : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun _ : ℝ => mu i ^ 2) y| ≤ M := by
    intro j
    refine ⟨upper ^ 2 + 1, by positivity, ?_⟩
    intro i y _hy
    rw [iteratedDeriv_const]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
      have hb := pow_le_pow_left₀ (hlower.trans_le (hmu i).1).le (hmu i).2 2
      linarith only [hb]
    · simp only [abs_zero]
      positivity
  apply RightTailJetPropagation.exists_uniform_iterated_bound_of_second_order_equation
    w (fun i _ => mu i ^ 2) f (fun i => mu i + k) Y
    (fun i => (hw i).1) (fun _ => contDiff_const) hf (fun i => (hw i).2.2) hcoeff hforcing
  obtain ⟨D, hD, hd⟩ := hfirst
  refine ⟨D, hD, ?_⟩
  intro i y hy
  rw [(hw i).2.1]
  exact hd i y hy

end GiantVortex.RightTailCoefficientAssembly

end
