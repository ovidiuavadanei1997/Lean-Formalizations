module

public import GiantVortex.CHMOLeftGerm
public import GiantVortex.CHMOEnergy
import GiantVortex.CHMOExponentialBarrier
import GiantVortex.CHMOStripBounds
import GiantVortex.InterfaceReverseScaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace GiantVortex.CHMO

/-- Positive gauge curvature gives a concrete affine lower bound and forces
the supplied global gauge profile to tend to infinity. -/
theorem gauge_tendsto_atTop_of_positive_global_solution (Ψ A : ℝ → ℝ)
    (hA : ContDiff ℝ 2 A) (hode : ∀ x, deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨpos : ∀ x, 0 < Ψ x) (hApos : ∀ x, 0 < A x) (hAprime : ∀ x, 0 < deriv A x) :
    (∀ x ≥ (0 : ℝ), A 0 + deriv A 0 * x ≤ A x) ∧ Tendsto A atTop atTop := by
  have hcurv : ∀ x, 0 ≤ deriv (deriv A) x := by
    intro x
    rw [hode x]
    exact (mul_pos (sq_pos_of_pos (hΨpos x)) (hApos x)).le
  have hmono : Monotone (deriv A) := monotone_of_deriv_nonneg hA.differentiable_deriv_two hcurv
  have hlower : ∀ x ≥ (0 : ℝ), A 0 + deriv A 0 * x ≤ A x := by
    intro x hx
    have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      hA.continuous.continuousOn (hA.differentiable (by decide)).differentiableOn
      (fun t ht => hmono (interior_subset ht)) 0 le_rfl x hx hx
    simp only [sub_zero] at h
    linarith only [h]
  refine ⟨hlower, tendsto_atTop.mpr ?_⟩
  intro R
  filter_upwards [eventually_ge_atTop (max (0 : ℝ) ((R - A 0) / deriv A 0))] with x hx
  have hxzero : 0 ≤ x := (le_max_left _ _).trans hx
  have hxlarge : (R - A 0) / deriv A 0 ≤ x := (le_max_right _ _).trans hx
  have hm : R - A 0 ≤ deriv A 0 * x := by
    simpa only [mul_comm] using (div_le_iff₀ (hAprime 0)).mp hxlarge
  linarith only [hm, hlower x hxzero]

/-- The actual strip Grönwall estimate supplies a single exponential gauge
bound on the whole right half-line. -/
theorem gauge_exp_bound_of_global_strip {κ : ℝ} (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hstrip : ∀ x, 0 < Ψ x ∧ Ψ x < 1) :
    ∃ B ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), A x ≤ B * Real.exp x := by
  let Y := GiantVortex.CHMOIVP.state Ψ A
  let B := GiantVortex.CHMOStrip.gaugeInitialBound (Y 0)
  have hYd := GiantVortex.CHMOIVP.state_hasDerivAt κ Ψ A hΨ hA hode
  have hY : Continuous Y := continuous_iff_continuousAt.mpr
    (fun t => (hYd t).continuousAt)
  refine ⟨B, GiantVortex.CHMOStrip.gaugeInitialBound_nonneg _, ?_⟩
  intro x hx
  have hg := GiantVortex.CHMOStrip.gauge_pair_bound_on_strip κ 0 x Y hY.continuousOn
    (fun t _ => (hYd t).hasDerivWithinAt)
    (fun t _ => by
      change |Ψ t| ≤ 1
      rw [abs_of_pos (hstrip t).1]
      exact (hstrip t).2.le) x ⟨hx, le_rfl⟩
  change max |A x| |deriv A x| ≤ B * Real.exp (x - 0) at hg
  simp only [sub_zero] at hg
  exact (le_abs_self _).trans ((le_max_left _ _).trans hg)

/-- Gauge divergence forces an actual fixed scalar curvature gap eventually. -/
theorem eventually_scalar_curvature_nine {κ : ℝ} (hκ : 0 < κ) (Ψ A : ℝ → ℝ)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hΨpos : ∀ x, 0 < Ψ x) (hAinf : Tendsto A atTop atTop) :
    ∀ᶠ x : ℝ in atTop, 9 * Ψ x ≤ deriv (deriv Ψ) x := by
  have hlarge := (hAinf.const_mul_atTop hκ).eventually_ge_atTop (κ + 3)
  filter_upwards [hlarge] with x hx
  have hprod : 0 ≤ (κ * A x - (κ + 3)) * (κ * A x + (κ + 3)) :=
    mul_nonneg (sub_nonneg.mpr hx) (by linarith)
  have hcoeff : 9 ≤ κ ^ 2 * (A x ^ 2 - 1) := by nlinarith only [hprod, hκ]
  have hm := mul_le_mul_of_nonneg_right hcoeff (hΨpos x).le
  have hr := mul_nonneg (mul_nonneg (sq_nonneg κ) (hΨpos x).le) (sq_nonneg (Ψ x))
  rw [hode x]
  nlinarith only [hm, hr]

/-- Concrete scalar, gauge and product bounds follow from the actual strip
estimate and the proved exponential maximum principle. -/
theorem coarse_decay_of_global_monotone_leftGerm {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hs : ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x) :
    ∃ a C B : ℝ, 0 ≤ a ∧ 0 < C ∧ 0 ≤ B ∧ ∀ x ≥ a,
      Ψ x ≤ C * Real.exp (-3 * x) ∧ A x ≤ B * Real.exp x ∧
        Ψ x * A x ≤ (C * B) * Real.exp (-2 * x) ∧
        9 * Ψ x ≤ deriv (deriv Ψ) x := by
  have hAinf := (gauge_tendsto_atTop_of_positive_global_solution Ψ A hg.gauge_regular
    (fun x => (hode x).2) (fun x => (hs x).1) (fun x => (hs x).2.2.2.1)
    (fun x => (hs x).2.2.2.2)).2
  obtain ⟨B, hB, hAbound⟩ := gauge_exp_bound_of_global_strip Ψ A hg.psi_regular hg.gauge_regular
    hode (fun x => ⟨(hs x).1, (hs x).2.1⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_scalar_curvature_nine hκ Ψ A
    (fun x => (hode x).1) (fun x => (hs x).1) hAinf)
  let a : ℝ := max T 0
  let C : ℝ := Ψ a * Real.exp (3 * a)
  have ha : 0 ≤ a := le_max_right _ _
  have hTa : T ≤ a := le_max_left _ _
  have hC : 0 < C := mul_pos (hs a).1 (Real.exp_pos _)
  have hbar := GiantVortex.CHMOBarrier.le_exp_of_bounded_nonneg_curvature
    (q := (3 : ℝ)) (a := a) (M := 1) (by norm_num) hg.psi_regular
    (fun x _ => ⟨(hs x).1.le, (hs x).2.1.le⟩)
    (fun x hx => by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hT x (hTa.trans hx))
  refine ⟨a, C, B, ha, hC, hB, ?_⟩
  intro x hx
  have hscalar : Ψ x ≤ C * Real.exp (-3 * x) := by
    calc
      Ψ x ≤ Ψ a * Real.exp (-3 * (x - a)) := hbar x hx
      _ = _ := by
        dsimp only [C]
        rw [show -3 * (x - a) = 3 * a + -3 * x by ring, Real.exp_add]
        ring
  have hgauge := hAbound x (ha.trans hx)
  have hproduct : Ψ x * A x ≤ (C * B) * Real.exp (-2 * x) := by
    calc
      Ψ x * A x ≤ (C * Real.exp (-3 * x)) * (B * Real.exp x) :=
        mul_le_mul hscalar hgauge (hs x).2.2.2.1.le (mul_pos hC (Real.exp_pos _)).le
      _ = _ := by
        have he : Real.exp (-3 * x) * Real.exp x = Real.exp (-2 * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          _ = (C * B) * (Real.exp (-3 * x) * Real.exp x) := by ring
          _ = _ := by rw [he]
  exact ⟨hscalar, hgauge, hproduct, hT x (hTa.trans hx)⟩

private theorem tendsto_exp_negative_rate_normal {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => Real.exp (-q * x)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))

/-- The scalar value, scalar derivative, and scalar-gauge product vanish at
the normal end. These are consequences of the actual decay and curvature
estimates, without any assumed right endpoint. -/
theorem scalar_normal_limits_of_global_monotone_leftGerm {κ X F G : ℝ}
    (α : Ioo (0 : ℝ) 2) (hκ : 0 < κ) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hs : ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x) :
    Tendsto Ψ atTop (𝓝 0) ∧ Tendsto (deriv Ψ) atTop (𝓝 0) ∧
      Tendsto (fun x => Ψ x * A x) atTop (𝓝 0) := by
  obtain ⟨a, C, B, _, _, _, hb⟩ := coarse_decay_of_global_monotone_leftGerm α hκ hg hode hs
  have hΨlim : Tendsto Ψ atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => C * Real.exp (-3 * x))
    · filter_upwards [eventually_ge_atTop a] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (hs x).1]
      exact (hb x hx).1
    · simpa only [mul_zero] using
        (tendsto_exp_negative_rate_normal (by norm_num : (0 : ℝ) < 3)).const_mul C
  have hproduct : Tendsto (fun x => Ψ x * A x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => (C * B) * Real.exp (-2 * x))
    · filter_upwards [eventually_ge_atTop a] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hs x).1 (hs x).2.2.2.1)]
      exact (hb x hx).2.2.1
    · simpa only [mul_zero] using
        (tendsto_exp_negative_rate_normal (by norm_num : (0 : ℝ) < 2)).const_mul (C * B)
  have hsecond : ∀ᶠ x : ℝ in atTop, 0 ≤ deriv (deriv Ψ) x := by
    filter_upwards [eventually_ge_atTop a] with x hx
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (hs x).1.le).trans (hb x hx).2.2.2
  have hderiv := GiantVortex.tendsto_deriv_of_affine_of_eventually_nonneg_second Ψ 0 0
    hg.psi_regular (by simpa only [zero_mul, zero_add, sub_zero] using hΨlim) hsecond
  exact ⟨hΨlim, hderiv, hproduct⟩

private theorem tendsto_zero_of_left_normalized_normal {f : ℝ → ℝ} {q L : ℝ}
    (hq : 0 < q) (hf : Tendsto (fun x => f x / Real.exp (q * x)) atBot (𝓝 L)) :
    Tendsto f atBot (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (q * x)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos hq).mpr tendsto_id)
  have ht := he.mul hf
  simp only [zero_mul] at ht
  convert ht using 1
  funext x
  exact (mul_div_cancel₀ (f x) (Real.exp_ne_zero _)).symm

/-- The actual left leading limits determine the conserved energy value.
No prescribed energy constant or right endpoint is a premise. -/
theorem energy_eq_half_of_global_leftGerm {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x) (x : ℝ) :
    GiantVortex.CHMOEnergy.energy κ Ψ A x = κ ^ 2 / 2 := by
  have hdΨ := tendsto_zero_of_left_normalized_normal α.property.1 hg.scalar_derivative_leading
  have hdA : Tendsto (deriv A) atBot (𝓝 0) := by
    apply tendsto_zero_of_left_normalized_normal (q := 1) (by norm_num)
    simpa only [one_mul] using hg.gauge_derivative_leading
  have ht := (hdΨ.pow 2).add
    (((((hdA.pow 2).sub ((hg.psi_left.pow 4).div_const 2)).add (hg.psi_left.pow 2)).sub
      ((hg.psi_left.pow 2).mul (hg.gauge_left.pow 2))).const_mul (κ ^ 2))
  have hElim : Tendsto (GiantVortex.CHMOEnergy.energy κ Ψ A) atBot (𝓝 (κ ^ 2 / 2)) := by
    convert ht using 1
    · rfl
    · congr 1
      ring
  have hconst (u v : ℝ) : GiantVortex.CHMOEnergy.energy κ Ψ A u =
      GiantVortex.CHMOEnergy.energy κ Ψ A v := by
    exact GiantVortex.CHMOEnergy.energy_const (s := univ) isOpen_univ convex_univ
      hg.psi_regular.contDiffOn hg.gauge_regular.contDiffOn
      (fun t _ => (hode t).1) (fun t _ => (hode t).2) (mem_univ u) (mem_univ v)
  have hc : Tendsto (GiantVortex.CHMOEnergy.energy κ Ψ A) atBot
      (𝓝 (GiantVortex.CHMOEnergy.energy κ Ψ A x)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun y => hconst x y)
  exact tendsto_nhds_unique hc hElim

/-- A supplied global monotone CHMO left germ has the actual normal scalar
endpoints and the critical magnetic slope. No right derivative endpoint or
finite affine intercept is assumed. -/
theorem normal_endpoints_of_global_monotone_leftGerm {κ X F G : ℝ}
    (α : Ioo (0 : ℝ) 2) (hκ : 0 < κ) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hs : ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x) :
    Tendsto Ψ atTop (𝓝 0) ∧ Tendsto (deriv Ψ) atTop (𝓝 0) ∧
      Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2)) := by
  obtain ⟨hΨlim, hdΨlim, hproduct⟩ := scalar_normal_limits_of_global_monotone_leftGerm α hκ hg hode hs
  have henergy := energy_eq_half_of_global_leftGerm α hg hode
  have ht := ((tendsto_const_nhds (x := κ ^ 2 / 2)).sub (hdΨlim.pow 2)).add
    (((((hΨlim.pow 4).div_const 2).sub (hΨlim.pow 2)).add (hproduct.pow 2)).const_mul (κ ^ 2))
  have hsqmul : Tendsto (fun x => κ ^ 2 * (deriv A x) ^ 2) atTop (𝓝 (κ ^ 2 / 2)) := by
    convert ht using 1
    · funext x
      have he := henergy x
      unfold GiantVortex.CHMOEnergy.energy at he
      linear_combination he
    · congr 1
      ring
  have hsq : Tendsto (fun x => (deriv A x) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    convert hsqmul.div_const (κ ^ 2) using 1
    · funext x
      field_simp [ne_of_gt hκ]
    · field_simp [ne_of_gt hκ]
  have hroot : Tendsto (deriv A) atTop (𝓝 (Real.sqrt (1 / 2 : ℝ))) := by
    convert hsq.sqrt using 1
    funext x
    exact (Real.sqrt_sq (hs x).2.2.2.2.le).symm
  exact ⟨hΨlim, hdΨlim, by
    simpa only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] using hroot⟩

end GiantVortex.CHMO

end
