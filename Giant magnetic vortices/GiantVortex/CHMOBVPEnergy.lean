module

public import GiantVortex.CHMOEnergy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import GiantVortex.CHMOScalarMonotonicity
import GiantVortex.CHMONormalEndpoint
import GiantVortex.CHMOExponentialBarrier
import GiantVortex.InterfaceReverseScaling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy and the superconducting gauge endpoint for every raw CHMO competitor

The hypotheses below are the global classical equations and the four source
endpoints. No left-germ representation or leading-coefficient assumption is
used. The scalar derivative and scalar-gauge product at the normal end are
deduced from the actual curvature barrier and strip estimates before the
conserved energy is evaluated there.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOBVPEnergy

/-- A finite left value of a convex nondecreasing C² function forces its
derivative to vanish on the left. The proof uses the actual unit secants. -/
theorem tendsto_deriv_atBot_of_convex_limit (f : ℝ → ℝ) {L : ℝ}
    (hf : ContDiff ℝ 2 f) (hfirst : ∀ x, 0 ≤ deriv f x)
    (hsecond : ∀ x, 0 ≤ deriv (deriv f) x) (hlim : Tendsto f atBot (𝓝 L)) :
    Tendsto (deriv f) atBot (𝓝 0) := by
  have hd := hf.differentiable (by decide)
  have hconv : ConvexOn ℝ univ f := convexOn_of_deriv2_nonneg convex_univ
    hf.continuous.continuousOn hd.differentiableOn hf.differentiable_deriv_two.differentiableOn
    (fun x _ => hsecond x)
  have hplus : Tendsto (fun x : ℝ => x + 1) atBot atBot :=
    tendsto_atBot_add_const_right atBot 1 tendsto_id
  have hupper : Tendsto (fun x => f (x + 1) - f x) atBot (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hlim.comp hplus).sub hlim
  apply squeeze_zero_norm' (a := fun x => f (x + 1) - f x)
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hfirst x)]
    have hs := hconv.deriv_le_slope (mem_univ x) (mem_univ (x + 1)) (by linarith) (hd x)
    simpa only [slope_def_field, show x + 1 - x = 1 by ring, div_one] using hs
  · exact hupper

/-- The actual raw BVP endpoints imply a coarse scalar exponential barrier
and product decay, without assuming a left-germ characterization. -/
theorem coarse_decay_of_chmo_bvp (κ h : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0)) (hAright : Tendsto (deriv A) atTop (𝓝 h)) :
    ∃ a C B : ℝ, 0 ≤ a ∧ 0 < C ∧ 0 ≤ B ∧ ∀ x ≥ a,
      Ψ x ≤ C * Real.exp (-3 * x) ∧ A x ≤ B * Real.exp x ∧
        Ψ x * A x ≤ (C * B) * Real.exp (-2 * x) ∧
        9 * Ψ x ≤ deriv (deriv Ψ) x := by
  have hs := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ h Ψ A hκ hh hΨ hA hode
    hΨleft hΨright hAleft hAright
  have hAinf := (CHMO.gauge_tendsto_atTop_of_positive_global_solution Ψ A hA
    (fun x => (hode x).2) (fun x => (hs x).1) (fun x => (hs x).2.2.2.1)
    (fun x => (hs x).2.2.2.2.1)).2
  obtain ⟨B, hB, hAbound⟩ := CHMO.gauge_exp_bound_of_global_strip Ψ A hΨ hA
    hode (fun x => ⟨(hs x).1, (hs x).2.1⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (CHMO.eventually_scalar_curvature_nine hκ Ψ A
    (fun x => (hode x).1) (fun x => (hs x).1) hAinf)
  let a : ℝ := max T 0
  let C : ℝ := Ψ a * Real.exp (3 * a)
  have ha : 0 ≤ a := le_max_right _ _
  have hTa : T ≤ a := le_max_left _ _
  have hC : 0 < C := mul_pos (hs a).1 (Real.exp_pos _)
  have hbar := CHMOBarrier.le_exp_of_bounded_nonneg_curvature
    (q := (3 : ℝ)) (a := a) (M := 1) (by norm_num) hΨ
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

private theorem tendsto_exp_negative_rate {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => Real.exp (-q * x)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))

/-- Both additional normal-end limits needed to evaluate the energy follow
from the raw source BVP, rather than from any derivative endpoint premise. -/
theorem scalar_normal_limits_of_chmo_bvp (κ h : ℝ) (Ψ A : ℝ → ℝ)
    (hκ : 0 < κ) (hh : 0 < h) (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0)) (hAright : Tendsto (deriv A) atTop (𝓝 h)) :
    Tendsto (deriv Ψ) atTop (𝓝 0) ∧ Tendsto (fun x => Ψ x * A x) atTop (𝓝 0) := by
  have hs := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ h Ψ A hκ hh hΨ hA hode
    hΨleft hΨright hAleft hAright
  obtain ⟨a, C, B, _, _, _, hb⟩ := coarse_decay_of_chmo_bvp κ h Ψ A hκ hh hΨ hA hode
    hΨleft hΨright hAleft hAright
  have hproduct : Tendsto (fun x => Ψ x * A x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => (C * B) * Real.exp (-2 * x))
    · filter_upwards [eventually_ge_atTop a] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hs x).1 (hs x).2.2.2.1)]
      exact (hb x hx).2.2.1
    · simpa only [mul_zero] using
        (tendsto_exp_negative_rate (by norm_num : (0 : ℝ) < 2)).const_mul (C * B)
  have hsecond : ∀ᶠ x : ℝ in atTop, 0 ≤ deriv (deriv Ψ) x := by
    filter_upwards [eventually_ge_atTop a] with x hx
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (hs x).1.le).trans (hb x hx).2.2.2
  have hderiv := GiantVortex.tendsto_deriv_of_affine_of_eventually_nonneg_second Ψ 0 0
    hΨ (by simpa only [zero_mul, zero_add, sub_zero] using hΨright) hsecond
  exact ⟨hderiv, hproduct⟩

/-- Every global classical CHMO competitor with the source's four endpoints
has this exact conserved energy, with no leading-coefficient hypothesis. -/
theorem energy_eq_of_chmo_bvp (κ h : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0)) (hAright : Tendsto (deriv A) atTop (𝓝 h)) (x : ℝ) :
    CHMOEnergy.energy κ Ψ A x = κ ^ 2 * h ^ 2 := by
  obtain ⟨hdΨ, hproduct⟩ := scalar_normal_limits_of_chmo_bvp κ h Ψ A hκ hh hΨ hA hode
    hΨleft hΨright hAleft hAright
  have ht := (hdΨ.pow 2).add
    (((((hAright.pow 2).sub ((hΨright.pow 4).div_const 2)).add (hΨright.pow 2)).sub
      (hproduct.pow 2)).const_mul (κ ^ 2))
  have hElim : Tendsto (CHMOEnergy.energy κ Ψ A) atTop (𝓝 (κ ^ 2 * h ^ 2)) := by
    convert ht using 1
    · funext t
      unfold CHMOEnergy.energy
      ring
    · congr 1
      ring
  have hconst (u v : ℝ) : CHMOEnergy.energy κ Ψ A u = CHMOEnergy.energy κ Ψ A v :=
    CHMOEnergy.energy_const (s := univ) isOpen_univ convex_univ hΨ.contDiffOn hA.contDiffOn
      (fun t _ => (hode t).1) (fun t _ => (hode t).2) (mem_univ u) (mem_univ v)
  have hc : Tendsto (CHMOEnergy.energy κ Ψ A) atTop (𝓝 (CHMOEnergy.energy κ Ψ A x)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun y => hconst x y)
  exact tendsto_nhds_unique hc hElim

/-- The critical magnetic slope gives the source energy κ²/2 for every raw
BVP competitor, independently of any constructed germ family. -/
theorem energy_eq_half_of_chmo_bvp (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hAright : Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2))) (x : ℝ) :
    CHMOEnergy.energy κ Ψ A x = κ ^ 2 / 2 := by
  calc
    CHMOEnergy.energy κ Ψ A x = κ ^ 2 * (1 / Real.sqrt 2) ^ 2 :=
      energy_eq_of_chmo_bvp κ (1 / Real.sqrt 2) Ψ A hκ
        (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hΨ hA hode
        hΨleft hΨright hAleft hAright x
    _ = κ ^ 2 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- The gauge derivative vanishes at the superconducting endpoint for the
entire raw BVP class. No differentiated asymptotic expansion is assumed. -/
theorem gauge_derivative_left_of_chmo_bvp (κ h : ℝ) (Ψ A : ℝ → ℝ)
    (hκ : 0 < κ) (hh : 0 < h) (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0)) (hAright : Tendsto (deriv A) atTop (𝓝 h)) :
    Tendsto (deriv A) atBot (𝓝 0) := by
  have hs := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ h Ψ A hκ hh hΨ hA hode
    hΨleft hΨright hAleft hAright
  exact tendsto_deriv_atBot_of_convex_limit A hA (fun x => (hs x).2.2.2.2.1.le)
    (fun x => (hs x).2.2.2.2.2.le) hAleft

end GiantVortex.CHMOBVPEnergy

end
