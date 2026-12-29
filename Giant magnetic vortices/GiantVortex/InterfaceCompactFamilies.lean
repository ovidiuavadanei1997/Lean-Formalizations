/-
Actual Ascoli input data from arbitrary literal BVP families. No canonical
orbit selector, parameter continuity, tail premise, IVP existence or gluing
input is assumed. All constants are derived from the same actual supplied
profiles and common explicit parameter/cutoff data.
-/
module

public import GiantVortex.InterfaceAffinePhaseBounds
public import GiantVortex.CHMOIVP
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceCompactFamilies

private theorem signs_energy {β : Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    (∀ y : ℝ, 0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
      0 < U.2 y ∧ -Real.sqrt (β : ℝ) < deriv U.2 y ∧ deriv U.2 y < 0 ∧
      0 < deriv (deriv U.2) y) ∧
    (∀ y : ℝ, (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
      U.2 y ^ 2 * U.1 y ^ 2 + ((β : ℝ) / 2) * (1 - U.1 y ^ 2) ^ 2) := by
  obtain ⟨V, _hV, huniq, hs, hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [hUV]
  exact ⟨hs, hH⟩

private theorem actual_state_hasDerivAt {β : Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (x : ℝ) :
    HasDerivAt (CHMOIVP.state U.1 U.2)
      ![deriv U.1 x, deriv (deriv U.1) x, deriv U.2 x, deriv (deriv U.2) x] x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt U.1 (deriv U.1 x) x
    exact (hU.1.differentiable (by norm_num) x).hasDerivAt
  · change HasDerivAt (deriv U.1) (deriv (deriv U.1) x) x
    exact (hU.1.differentiable_deriv_two x).hasDerivAt
  · change HasDerivAt U.2 (deriv U.2 x) x
    exact (hU.2.1.differentiable (by norm_num) x).hasDerivAt
  · change HasDerivAt (deriv U.2) (deriv (deriv U.2) x) x
    exact (hU.2.1.differentiable_deriv_two x).hasDerivAt

/-- All quantitative inputs are proved from the arbitrary literal BVP.
The norm is the standard finite-Pi supremum norm of the actual Cauchy state. -/
theorem quantitative_bounds {β : Ioo (0 : ℝ) 4} {b a : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (x : ℝ) :
    |U.2 x| ≤ 3 * a + 1 + 2 * |x| ∧
      |deriv U.1 x| ≤ |U.2 x| + 2 ∧
      |deriv U.2 x| ≤ 2 ∧
      |deriv (deriv U.1) x| ≤ U.2 x ^ 2 + 4 ∧
      |deriv (deriv U.2) x| ≤ 2 * |U.2 x| ∧
      ‖CHMOIVP.state U.1 U.2 x‖ ≤ 3 * a + 5 + 2 * |x| := by
  obtain ⟨hs, hH⟩ := signs_energy hU
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans ha
  have hΓ0 := InterfaceAffinePhaseBounds.gauge_at_zero_le hb hbβ ha hba hU
  have hroot : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hΓd : Differentiable ℝ U.2 := hU.2.1.differentiable (by norm_num)
  have hΓprime : ∀ t, |deriv U.2 t| ≤ 2 := by
    intro t
    rw [abs_of_nonpos (hs t).2.2.2.2.2.1.le]
    linarith only [hroot, (hs t).2.2.2.2.1]
  have hΓlip : |U.2 x - U.2 0| ≤ 2 * |x| := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ht : t ∈ (univ : Set ℝ)) => hΓd t)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hΓprime t)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ x)
    simpa only [sub_zero, Real.norm_eq_abs] using hm
  have hΓbound : |U.2 x| ≤ 3 * a + 1 + 2 * |x| := by
    rw [abs_of_pos (hs x).2.2.2.1]
    linarith only [hΓ0, hΓlip, le_abs_self (U.2 x - U.2 0)]
  have hφsq : U.1 x ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      (sq_le_sq₀ (hs x).1.le (by norm_num : (0 : ℝ) ≤ 1)).mpr (hs x).2.1.le
  have honesq : (1 - U.1 x ^ 2) ^ 2 ≤ 1 := by
    have hn : 0 ≤ 1 - U.1 x ^ 2 := by linarith only [hφsq]
    have hu : 1 - U.1 x ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (U.1 x)]
    simpa only [one_pow] using (sq_le_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1)).mpr hu
  have hΓφsq : U.2 x ^ 2 * U.1 x ^ 2 ≤ U.2 x ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hφsq (sq_nonneg (U.2 x))
  have hpot : ((β : ℝ) / 2) * (1 - U.1 x ^ 2) ^ 2 ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left honesq
      (div_nonneg β.property.1.le (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith only [hm, β.property.2]
  have hφprime_sq : (deriv U.1 x) ^ 2 ≤ U.2 x ^ 2 + 2 := by
    nlinarith only [hH x, hΓφsq, hpot, sq_nonneg (deriv U.2 x)]
  have hφprime : |deriv U.1 x| ≤ |U.2 x| + 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |U.2 x| + 2)).mp
    rw [sq_abs]
    nlinarith only [hφprime_sq, abs_nonneg (U.2 x), sq_abs (U.2 x)]
  have hβφ : (β : ℝ) * U.1 x ≤ 4 := by
    have hm := mul_le_mul_of_nonneg_left (hs x).2.1.le β.property.1.le
    nlinarith only [hm, β.property.2]
  have hnonneg_cubic : 0 ≤ (β : ℝ) * U.1 x * U.1 x ^ 2 :=
    mul_nonneg (mul_nonneg β.property.1.le (hs x).1.le) (sq_nonneg (U.1 x))
  have hnonpos_cubic : (β : ℝ) * U.1 x * (U.1 x ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg β.property.1.le (hs x).1.le)
      (sub_nonpos.mpr hφsq)
  have hΓφ_nonneg : 0 ≤ U.2 x ^ 2 * U.1 x :=
    mul_nonneg (sq_nonneg (U.2 x)) (hs x).1.le
  have hΓφ_upper : U.2 x ^ 2 * U.1 x ≤ U.2 x ^ 2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hs x).2.1.le (sq_nonneg (U.2 x))
  have hφsecond_lower : -4 ≤ deriv (deriv U.1) x := by
    rw [hU.2.2.1]
    nlinarith only [hβφ, hnonneg_cubic, hΓφ_nonneg]
  have hφsecond_upper : deriv (deriv U.1) x ≤ U.2 x ^ 2 := by
    rw [hU.2.2.1]
    nlinarith only [hnonpos_cubic, hΓφ_upper]
  have hφsecond : |deriv (deriv U.1) x| ≤ U.2 x ^ 2 + 4 := by
    rw [abs_le]
    constructor <;> nlinarith only [hφsecond_lower, hφsecond_upper, sq_nonneg (U.2 x)]
  have hΓsecond : |deriv (deriv U.2) x| ≤ 2 * |U.2 x| := by
    rw [abs_of_nonneg (hs x).2.2.2.2.2.2.le, hU.2.2.2.1,
      abs_of_pos (hs x).2.2.2.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hφsq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hs x).2.2.2.1.le)
  have hM : 0 ≤ 3 * a + 5 + 2 * |x| := by positivity
  have hstate : ‖CHMOIVP.state U.1 U.2 x‖ ≤ 3 * a + 5 + 2 * |x| := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |U.1 x| ≤ 3 * a + 5 + 2 * |x|
      rw [abs_of_pos (hs x).1]
      nlinarith only [(hs x).2.1, ha0, abs_nonneg x]
    · change |deriv U.1 x| ≤ 3 * a + 5 + 2 * |x|
      linarith only [hφprime, hΓbound]
    · change |U.2 x| ≤ 3 * a + 5 + 2 * |x|
      linarith only [hΓbound]
    · change |deriv U.2 x| ≤ 3 * a + 5 + 2 * |x|
      nlinarith only [hΓprime x, ha0, abs_nonneg x]
  exact ⟨hΓbound, hφprime, hΓprime x, hφsecond, hΓsecond, hstate⟩

/-- Uniform finite-window Lipschitz bound for the actual four-coordinate state.
The window is [-|T|,|T|], so every real T is a valid input. -/
theorem state_window_lipschitz {β : Ioo (0 : ℝ) 4} {b a : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U)
    (T x y : ℝ) (hx : x ∈ Icc (-|T|) |T|) (hy : y ∈ Icc (-|T|) |T|) :
    ‖CHMOIVP.state U.1 U.2 y - CHMOIVP.state U.1 U.2 x‖ ≤
      (3 * a + 4 + 2 * |T|) ^ 2 * ‖y - x‖ := by
  let G : ℝ := 3 * a + 1 + 2 * |T|
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans ha
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hK : 0 ≤ (G + 3) ^ 2 := sq_nonneg _
  have hWdiff : Differentiable ℝ (CHMOIVP.state U.1 U.2) :=
    fun t => (actual_state_hasDerivAt hU t).differentiableAt
  have hderiv : ∀ t ∈ Icc (-|T|) |T|,
      ‖deriv (CHMOIVP.state U.1 U.2) t‖ ≤ (G + 3) ^ 2 := by
    intro t ht
    obtain ⟨hΓ, hφp, hΓp, hφpp, hΓpp, _hstate⟩ :=
      quantitative_bounds hb hbβ ha hba hU t
    have ht_abs : |t| ≤ |T| := abs_le.mpr ht
    have hΓG : |U.2 t| ≤ G := by dsimp only [G]; linarith only [hΓ, ht_abs]
    have hΓsq : U.2 t ^ 2 ≤ G ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (U.2 t)) hG).mpr hΓG
    have hφpG : |deriv U.1 t| ≤ G + 2 := by linarith only [hφp, hΓG]
    have hφppG : |deriv (deriv U.1) t| ≤ G ^ 2 + 4 :=
      hφpp.trans (by linarith only [hΓsq])
    have hΓppG : |deriv (deriv U.2) t| ≤ 2 * G := by linarith only [hΓpp, hΓG]
    rw [(actual_state_hasDerivAt hU t).deriv]
    apply (pi_norm_le_iff_of_nonneg hK).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |deriv U.1 t| ≤ (G + 3) ^ 2
      nlinarith only [hφpG, hG, sq_nonneg G]
    · change |deriv (deriv U.1) t| ≤ (G + 3) ^ 2
      nlinarith only [hφppG, hG]
    · change |deriv U.2 t| ≤ (G + 3) ^ 2
      nlinarith only [hΓp, hG, sq_nonneg G]
    · change |deriv (deriv U.2) t| ≤ (G + 3) ^ 2
      nlinarith only [hΓppG, hG, sq_nonneg G]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ht : t ∈ Icc (-|T|) |T|) => hWdiff t) hderiv
    (convex_Icc (-|T|) |T|) hx hy
  have hconst : (G + 3) ^ 2 = (3 * a + 4 + 2 * |T|) ^ 2 := by
    dsimp only [G]
    ring
  simpa only [hconst] using hlip

theorem family_ascoli_data (βs : ℕ → Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ)) (b a : ℝ)
    (hb : 0 < b) (hbβ : ∀ n, b ≤ (βs n : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (hU : ∀ n, InterfaceSolution (βs n) (Us n)) :
    Equicontinuous (fun n x => CHMOIVP.state (Us n).1 (Us n).2 x) ∧
      ∀ x : ℝ, ∃ M : ℝ, ∀ n : ℕ, ‖CHMOIVP.state (Us n).1 (Us n).2 x‖ ≤ M := by
  constructor
  · intro x₀
    let T : ℝ := |x₀| + 1
    let K : ℝ := (3 * a + 4 + 2 * |T|) ^ 2
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hx₀ : x₀ ∈ Icc (-|T|) |T| := by
      apply abs_le.mp
      rw [abs_of_nonneg hT]
      dsimp only [T]
      linarith
    have hmod : Tendsto (fun y : ℝ => K * dist y x₀) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => K * dist y x₀) :=
        continuous_const.mul (continuous_id.dist continuous_const)
      simpa only [dist_self, mul_zero] using hc.tendsto x₀
    apply Metric.equicontinuousAt_of_continuity_modulus
      (fun y : ℝ => K * dist y x₀) hmod
      (fun n x => CHMOIVP.state (Us n).1 (Us n).2 x)
    filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with y hy
    have hy_dist : |y - x₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hy_abs : |y| ≤ |T| := by
      rw [abs_of_nonneg hT]
      have htri : |y| ≤ |y - x₀| + |x₀| := by
        simpa only [sub_add_cancel] using abs_add_le (y - x₀) x₀
      dsimp only [T]
      linarith only [htri, hy_dist]
    have hyT : y ∈ Icc (-|T|) |T| := abs_le.mp hy_abs
    intro n
    have hlip := state_window_lipschitz hb (hbβ n) ha hba (hU n) T x₀ y hx₀ hyT
    calc
      dist (CHMOIVP.state (Us n).1 (Us n).2 x₀) (CHMOIVP.state (Us n).1 (Us n).2 y) =
          ‖CHMOIVP.state (Us n).1 (Us n).2 y - CHMOIVP.state (Us n).1 (Us n).2 x₀‖ := by
            rw [dist_eq_norm, norm_sub_rev]
      _ ≤ K * ‖y - x₀‖ := hlip
      _ = K * dist y x₀ := by rw [dist_eq_norm]
  · intro x
    refine ⟨3 * a + 5 + 2 * |x|, fun n => ?_⟩
    exact (quantitative_bounds hb (hbβ n) ha hba (hU n) x).2.2.2.2.2

end GiantVortex.InterfaceCompactFamilies

end
