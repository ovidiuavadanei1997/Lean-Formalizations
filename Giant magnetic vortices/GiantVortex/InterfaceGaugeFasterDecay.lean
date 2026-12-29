module

public import GiantVortex.InterfaceJacobiCoefficients
public import GiantVortex.CHMOExponentialBarrier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.InterfaceGaugeFasterDecay

open InterfaceJacobiCoefficients

local notation "P" => Ioo (0 : ℝ) 4

private theorem orbit_solution (β : P) : InterfaceSolution β (interfaceOrbit β) :=
  ((interfaceOrbit_characterization β).1 _).mpr rfl

private theorem exp_negative_rate {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y : ℝ => Real.exp (-r * y)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))

private theorem common_coarse (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ c C₀ C₁ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
      (|1 - (interfaceOrbit β).1 y| + |(interfaceOrbit β).2 y| ≤
        C₀ * Real.exp (-c * y)) ∧
      (|deriv (interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).2 y| ≤
        C₁ * Real.exp (-c * y)) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, hest, _⟩ := hN J hJ
  obtain ⟨C₀, hC₀, hzero⟩ := hest 0
  obtain ⟨C₁, hC₁, hone⟩ := hest 1
  refine ⟨c, C₀, C₁, hc, hC₀, hC₁, ?_⟩
  intro β hβ y hy
  constructor
  · simpa only [iteratedDeriv_zero] using (hzero β hβ).2 y hy
  · simpa only [iteratedDeriv_one, deriv_const_sub, abs_neg] using (hone β hβ).2 y hy

/-- Every fixed rate strictly below sqrt2 is an actual common gauge rate.
The same produced cutoff also gives the curvature comparison and genuinely
convergent improper-integral formula for the actual time derivative. -/
theorem exists_uniform_faster_gauge_bound
    (J : Set P) (hJ : IsCompact (closure J)) (ell : ℝ)
    (hell : 0 < ell) (hell2 : ell < Real.sqrt 2) :
    ∃ Y C : ℝ, 1 ≤ Y ∧ 0 < C ∧ ∀ β ∈ J, ∀ y : ℝ, Y ≤ y →
      ell ^ 2 ≤ 2 * (interfaceOrbit β).1 y ^ 2 ∧
      IntegrableOn (fun t : ℝ => 2 * (interfaceOrbit β).1 t ^ 2 * (interfaceOrbit β).2 t)
        (Ioi y) ∧
      deriv (interfaceOrbit β).2 y =
        -(∫ t : ℝ in Ioi y, 2 * (interfaceOrbit β).1 t ^ 2 * (interfaceOrbit β).2 t) ∧
      |(interfaceOrbit β).2 y| + |deriv (interfaceOrbit β).2 y| ≤
        C * Real.exp (-ell * y) := by
  obtain ⟨c, C₀, C₁, hc, hC₀, hC₁, hcoarse⟩ := common_coarse J hJ
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hellsq : ell ^ 2 < 2 := by nlinarith only [hell, hell2, hsqrt, hsqrt2]
  let d : ℝ := (2 - ell ^ 2) / 8
  have hd : 0 < d := by dsimp only [d]; positivity
  have hlim : Tendsto (fun y : ℝ => C₀ * Real.exp (-c * y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (exp_negative_rate hc).const_mul C₀
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hd))
  let Y : ℝ := max 1 Y₀
  have hY : 1 ≤ Y := le_max_left _ _
  have hY₀le : Y₀ ≤ Y := le_max_right _ _
  have hcurv (β : P) (hβ : β ∈ J) (t : ℝ) (ht : Y ≤ t) :
      ell ^ 2 ≤ 2 * (interfaceOrbit β).1 t ^ 2 := by
    have hco := (hcoarse β hβ t (hY.trans ht)).1
    have hdef : 1 - (interfaceOrbit β).1 t ≤ d := by
      have hnorm : |1 - (interfaceOrbit β).1 t| ≤ C₀ * Real.exp (-c * t) := by
        linarith only [hco, abs_nonneg ((interfaceOrbit β).2 t)]
      exact (le_abs_self _).trans (hnorm.trans (hY₀ t (hY₀le.trans ht)).le)
    dsimp only [d] at hdef
    nlinarith only [hdef, hellsq, sq_nonneg (1 - (interfaceOrbit β).1 t)]
  have hbounded (β : P) (hβ : β ∈ J) :
      ∀ t ≥ Y, 0 ≤ (interfaceOrbit β).2 t ∧ (interfaceOrbit β).2 t ≤ C₀ := by
    intro t ht
    have hs := (interfaceOrbit_characterization β).2.1 t
    have hco := (hcoarse β hβ t (hY.trans ht)).1
    have hnorm : |(interfaceOrbit β).2 t| ≤ C₀ * Real.exp (-c * t) := by
      linarith only [hco, abs_nonneg (1 - (interfaceOrbit β).1 t)]
    have hct : 0 ≤ c * t := mul_nonneg hc.le (zero_le_one.trans (hY.trans ht))
    have he : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hct])
    refine ⟨hs.2.2.2.1.le, ?_⟩
    calc
      (interfaceOrbit β).2 t ≤ |(interfaceOrbit β).2 t| := le_abs_self _
      _ ≤ C₀ * Real.exp (-c * t) := hnorm
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left he hC₀.le
      _ = C₀ := mul_one _
  let V : ℝ := C₀ * Real.exp (ell * Y)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hvalue (β : P) (hβ : β ∈ J) (y : ℝ) (hy : Y ≤ y) :
      (interfaceOrbit β).2 y ≤ V * Real.exp (-ell * y) := by
    have hU := orbit_solution β
    have hbarrier := CHMOBarrier.le_exp_of_bounded_nonneg_curvature hell hU.2.1
      (hbounded β hβ) (fun t ht => by
        rw [hU.2.2.2.1 t]
        have h := mul_le_mul_of_nonneg_right (hcurv β hβ t ht) ((hbounded β hβ t ht).1)
        nlinarith only [h])
    calc
      (interfaceOrbit β).2 y ≤ (interfaceOrbit β).2 Y * Real.exp (-ell * (y - Y)) :=
        hbarrier y hy
      _ ≤ C₀ * Real.exp (-ell * (y - Y)) :=
        mul_le_mul_of_nonneg_right (hbounded β hβ Y le_rfl).2 (Real.exp_pos _).le
      _ = V * Real.exp (-ell * y) := by
        dsimp only [V]
        rw [show -ell * (y - Y) = ell * Y + -ell * y by ring, Real.exp_add]
        ring
  let D : ℝ := 2 * V / ell
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨Y, V + D, hY, add_pos hV hD, ?_⟩
  intro β hβ
  have hU := orbit_solution β
  have hderivlim : Tendsto (deriv (interfaceOrbit β).2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t : ℝ => C₁ * Real.exp (-c * t))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs]
      have hco := (hcoarse β hβ t ht).2
      linarith only [hco, abs_nonneg (deriv (interfaceOrbit β).1 t)]
    · simpa only [mul_zero] using (exp_negative_rate hc).const_mul C₁
  let F : ℝ → ℝ := fun t => 2 * (interfaceOrbit β).1 t ^ 2 * (interfaceOrbit β).2 t
  have hFcont : Continuous F :=
    (continuous_const.mul (hU.1.continuous.pow 2)).mul hU.2.1.continuous
  have hFnonneg (t : ℝ) : 0 ≤ F t := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      ((interfaceOrbit_characterization β).2.1 t).2.2.2.1.le
  have hFbound (t : ℝ) (ht : Y ≤ t) : |F t| ≤ (2 * V) * Real.exp (-ell * t) := by
    have hs := (interfaceOrbit_characterization β).2.1 t
    have hpsq : (interfaceOrbit β).1 t ^ 2 ≤ 1 := by
      nlinarith only [hs.1, hs.2.1]
    rw [abs_of_nonneg (hFnonneg t)]
    calc
      F t ≤ 2 * (interfaceOrbit β).2 t := by
        have h := mul_le_mul_of_nonneg_right hpsq hs.2.2.2.1.le
        dsimp only [F]
        nlinarith only [h]
      _ ≤ 2 * (V * Real.exp (-ell * t)) :=
        mul_le_mul_of_nonneg_left (hvalue β hβ t ht) (by norm_num)
      _ = (2 * V) * Real.exp (-ell * t) := by ring
  intro y hy
  have hdom : IntegrableOn (fun t : ℝ => (2 * V) * Real.exp (-ell * t)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hell) y).const_mul (2 * V)
  have hint : IntegrableOn F (Ioi y) := by
    apply hdom.mono' hFcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hFbound t (hy.trans ht.le)
  have hΓderiv (t : ℝ) : HasDerivAt (deriv (interfaceOrbit β).2) (F t) t := by
    apply (hU.2.1.differentiable_deriv_two t).hasDerivAt.congr_deriv
    rw [hU.2.2.2.1 t]
    dsimp only [F]
    ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hΓderiv t) hint hderivlim
  have hrep : deriv (interfaceOrbit β).2 y = -(∫ t : ℝ in Ioi y, F t) := by
    linarith only [hFTC]
  have hderivbound : |deriv (interfaceOrbit β).2 y| ≤ D * Real.exp (-ell * y) := by
    have hs := (interfaceOrbit_characterization β).2.1 y
    calc
      |deriv (interfaceOrbit β).2 y| = ∫ t : ℝ in Ioi y, F t := by
        rw [abs_of_neg hs.2.2.2.2.2.1, hFTC, zero_sub]
      _ ≤ ∫ t : ℝ in Ioi y, (2 * V) * Real.exp (-ell * t) := by
        apply setIntegral_mono_on hint hdom measurableSet_Ioi
        intro t ht
        exact (le_abs_self _).trans (hFbound t (hy.trans ht.le))
      _ = D * Real.exp (-ell * y) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hell)]
        dsimp only [D]
        ring
  refine ⟨hcurv β hβ y hy, hint, hrep, ?_⟩
  have hΓabs : |(interfaceOrbit β).2 y| ≤ V * Real.exp (-ell * y) := by
    rw [abs_of_pos ((interfaceOrbit_characterization β).2.1 y).2.2.2.1]
    exact hvalue β hβ y hy
  calc
    _ ≤ V * Real.exp (-ell * y) + D * Real.exp (-ell * y) := add_le_add hΓabs hderivbound
    _ = (V + D) * Real.exp (-ell * y) := by ring

/-- The two literal off-diagonal coefficients inherit the faster gauge
rate, with common witnesses before parameters and times. -/
theorem exists_uniform_offdiagonal_faster_bound
    (J : Set P) (hJ : IsCompact (closure J)) (ell : ℝ)
    (hell : 0 < ell) (hell2 : ell < Real.sqrt 2) :
    ∃ Y M : ℝ, 1 ≤ Y ∧ 0 < M ∧ ∀ β ∈ J, ∀ y : ℝ, Y ≤ y →
      |q12 β y| + |q21 β y| ≤ M * Real.exp (-ell * y) := by
  obtain ⟨Y, C, hY, hC, hbound⟩ := exists_uniform_faster_gauge_bound J hJ ell hell hell2
  refine ⟨Y, 6 * C, hY, mul_pos (by norm_num) hC, ?_⟩
  intro β hβ y hy
  have h := (hbound β hβ y hy).2.2.2
  have hg : |(interfaceOrbit β).2 y| ≤ C * Real.exp (-ell * y) := by
    linarith only [h, abs_nonneg (deriv (interfaceOrbit β).2 y)]
  have hs := (interfaceOrbit_characterization β).2.1 y
  have hp : |(interfaceOrbit β).1 y| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2.1.le
  have hprod : |(interfaceOrbit β).2 y * (interfaceOrbit β).1 y| ≤
      C * Real.exp (-ell * y) := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hg hp (abs_nonneg _)
      (mul_nonneg hC.le (Real.exp_pos _).le)
  have hq12 : |q12 β y| ≤ 2 * (C * Real.exp (-ell * y)) := by
    change |2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y| ≤ _
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  have hq21 : |q21 β y| ≤ 4 * (C * Real.exp (-ell * y)) := by
    change |4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y| ≤ _
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  calc
    _ ≤ 2 * (C * Real.exp (-ell * y)) + 4 * (C * Real.exp (-ell * y)) := add_le_add hq12 hq21
    _ = (6 * C) * Real.exp (-ell * y) := by ring

/-- The original positive diagonal rate and the stronger prescribed
 off-diagonal rate remain distinct, with a single enlarged constant. -/
theorem exists_uniform_separated_coefficient_bounds
    (J : Set P) (hJ : IsCompact (closure J)) (ell : ℝ)
    (hell : 0 < ell) (hell2 : ell < Real.sqrt 2) :
    ∃ Y gamma M : ℝ, 1 ≤ Y ∧ 0 < gamma ∧ 0 < M ∧ ∀ β ∈ J, ∀ y : ℝ, Y ≤ y →
      (|q11 β y| + |q22 β y| ≤ M * Real.exp (-gamma * y)) ∧
      (|q12 β y| + |q21 β y| ≤ M * Real.exp (-ell * y)) := by
  obtain ⟨Y, C, hY, hC, hfast⟩ := exists_uniform_offdiagonal_faster_bound J hJ ell hell hell2
  obtain ⟨gamma, D, hgamma, hD, hslow⟩ := exists_uniform_right_tail_bound J hJ
  refine ⟨Y, gamma, D + C, hY, hgamma, add_pos hD hC, ?_⟩
  intro β hβ y hy
  constructor
  · have h := hslow β hβ y (hY.trans hy)
    have hdiag : |q11 β y| + |q22 β y| ≤ D * Real.exp (-gamma * y) := by
      linarith only [h, abs_nonneg (q12 β y), abs_nonneg (q21 β y),
        abs_nonneg (deriv (q11 β) y), abs_nonneg (deriv (q12 β) y),
        abs_nonneg (deriv (q21 β) y), abs_nonneg (deriv (q22 β) y)]
    exact hdiag.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.exp_pos _).le)
  · exact (hfast β hβ y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.exp_pos _).le)

end GiantVortex.InterfaceGaugeFasterDecay

end
