module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import GiantVortex.ScalarExponentialBarrier
import GiantVortex.RadialScalarMonotonicityOfMinimum
import GiantVortex.RadialTranslatedEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp exterior barriers for the actual radial minimizers.  The rate margins
are numerical hypotheses of these ordinary helpers; they are established from
the manuscript's spectral gap in the exterior-entry assembly. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

theorem exterior_classical_equations {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
    let H : ℝ → ℝ := fun u => 1 - U.1 u
    ContDiffOn ℝ 2 Γ (Ioi 0) ∧ ContDiffOn ℝ 2 H (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        deriv (deriv Γ) u + u⁻¹ * deriv Γ u = (u⁻¹ ^ 2 + 2 * U.1 u ^ 2) * Γ u ∧
        deriv (deriv H) u + u⁻¹ * deriv H u =
          β * U.1 u * (1 + U.1 u) * H u - Γ u ^ 2 * U.1 u := by
  obtain ⟨hφ, ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  dsimp only
  refine ⟨?_, contDiffOn_const.sub hφ, ?_⟩
  · intro u hu
    have hh := (RadialTranslationCalculus.contDiffAt_weighted_translate
      (n := (n : ℝ)) (R := 0) (y := u) ha (by simpa only [zero_add, mem_Ioi] using hu)).contDiffWithinAt
        (s := Ioi (0 : ℝ))
    simpa only [zero_add] using hh
  · intro u hu
    constructor
    · have hh := RadialTranslationCalculus.translated_gauge_equation
        (n := (n : ℝ)) (R := 0) (y := u) ha
        (by simpa only [zero_add, mem_Ioi] using hu)
        (by simpa only [zero_add] using (heq u hu).2)
      simp only [zero_add] at hh
      nlinarith only [hh]
    · have hdneg : deriv (fun x => -deriv U.1 x) u = -deriv (deriv U.1) u := deriv.neg
      rw [deriv_const_sub', hdneg]
      have hh := (heq u hu).1
      have hg : ((n : ℝ) / u * U.2 u) ^ 2 = (n : ℝ) ^ 2 / u ^ 2 * U.2 u ^ 2 := by ring
      rw [hg]
      nlinarith only [hh]

/-- The magnetic exponential supersolution, with a supplied spectral margin. -/
theorem magnetic_sharp_bound_of_entry {n : ℕ} {β a ε d rate : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha : 0 < a) (hd : 0 < d) (hrate : 0 < rate)
    (hentry : 1 - ε ≤ U.1 a) (hmagentry : (n : ℝ) / a * U.2 a ≤ 1)
    (hmargin : ∀ t ∈ Icc (1 - ε) 1, d ≤ 2 * t ^ 2 - rate ^ 2) :
    ∀ u ∈ Ici a, 0 ≤ (n : ℝ) / u * U.2 u ∧
      (n : ℝ) / u * U.2 u ≤ Real.exp (-rate * (u - a)) := by
  let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
  obtain ⟨hΓ, _, heq⟩ := exterior_classical_equations hn hU hmin
  have hlim : Tendsto Γ atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.const_mul (n : ℝ)).mul hU.2.2.2.2.2.2.2.1
    simpa only [Γ, div_eq_mul_inv, mul_zero, zero_mul] using hh
  have hφ : ∀ u ∈ Ici a, U.1 u ∈ Icc (1 - ε) 1 := fun u hu =>
    ⟨hentry.trans ((RadialScalarTurn.scalar_monotone_of_minimum hn hβ hU hmin)
      ha (ha.trans_le hu) hu),
      RadialCap.scalar_le_one_of_minimum hβ hU hmin u (ha.trans_le hu)⟩
  have hbound := scalar_exponential_supersolution (f := Γ) (p := fun u => u⁻¹)
    (V := fun u => u⁻¹ ^ 2 + 2 * U.1 u ^ 2) (g := fun _ => 0)
    (A := 1) ha hrate hΓ hlim hmagentry
    (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · exact fun u hu => ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg n) (ha.trans_le hu).le)
      (hU.2.2.2.1 u (ha.trans_le hu)).2, by simpa only [one_mul] using hbound u hu⟩
  · have hm := hmargin (U.1 u) (hφ u hu.le)
    nlinarith only [hm, hd, sq_nonneg rate, sq_nonneg u⁻¹]
  · have hh := (heq u (ha.trans hu)).1
    change deriv (deriv Γ) u + u⁻¹ * deriv Γ u -
      (u⁻¹ ^ 2 + 2 * U.1 u ^ 2) * Γ u = -(0 : ℝ)
    change deriv (deriv Γ) u + u⁻¹ * deriv Γ u =
      (u⁻¹ ^ 2 + 2 * U.1 u ^ 2) * Γ u at hh
    linarith only [hh]
  · have hm := hmargin (U.1 u) (hφ u hu.le)
    have hp : 0 ≤ u⁻¹ * rate := mul_nonneg (inv_nonneg.mpr (ha.trans hu).le) hrate.le
    have hm' : 0 ≤ u⁻¹ ^ 2 + 2 * U.1 u ^ 2 + u⁻¹ * rate - rate ^ 2 := by
      linarith only [hm, hd, hp, sq_nonneg u⁻¹]
    exact mul_nonneg hm' (by positivity)

/-- The scalar barrier dominates the squared magnetic forcing. -/
theorem scalar_sharp_bound_of_entry {n : ℕ} {β a ε d rateG rateH : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha : 0 < a) (hd : 0 < d) (hrateH : 0 < rateH) (hrates : rateH ≤ 2 * rateG)
    (hentry : 1 - ε ≤ U.1 a)
    (hmargin : ∀ t ∈ Icc (1 - ε) 1, d ≤ β * t * (1 + t) - rateH ^ 2)
    (hmag : ∀ u ∈ Ici a, (n : ℝ) / u * U.2 u ≤ Real.exp (-rateG * (u - a))) :
    ∀ u ∈ Ici a, 0 ≤ 1 - U.1 u ∧
      1 - U.1 u ≤ (1 + 1 / d) * Real.exp (-rateH * (u - a)) := by
  let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
  obtain ⟨_, hH, heq⟩ := exterior_classical_equations hn hU hmin
  have hφ : ∀ u ∈ Ici a, U.1 u ∈ Icc (1 - ε) 1 := fun u hu =>
    ⟨hentry.trans ((RadialScalarTurn.scalar_monotone_of_minimum hn hβ hU hmin)
      ha (ha.trans_le hu) hu),
      RadialCap.scalar_le_one_of_minimum hβ hU hmin u (ha.trans_le hu)⟩
  have hA : 1 ≤ 1 + 1 / d := le_add_of_nonneg_right (by positivity)
  have hdA : 1 ≤ d * (1 + 1 / d) := by
    rw [mul_add, mul_one, mul_one_div_cancel hd.ne']
    linarith only [hd]
  have hbound := scalar_exponential_supersolution (f := fun u => 1 - U.1 u)
    (p := fun u => u⁻¹) (V := fun u => β * U.1 u * (1 + U.1 u))
    (g := fun u => Γ u ^ 2 * U.1 u) (A := 1 + 1 / d)
    ha hrateH hH
    (by simpa only [sub_self] using hU.2.2.2.2.2.2.1.const_sub 1)
    (by have hp := (hU.2.2.2.1 a ha).1; linarith only [hp, hA])
    (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · exact fun u hu => ⟨sub_nonneg.mpr (hφ u hu).2, hbound u hu⟩
  · have hm := hmargin (U.1 u) (hφ u hu.le)
    linarith only [hm, hd, sq_nonneg rateH]
  · have hh := (heq u (ha.trans hu)).2
    change deriv (deriv (fun u => 1 - U.1 u)) u + u⁻¹ * deriv (fun u => 1 - U.1 u) u -
      β * U.1 u * (1 + U.1 u) * (1 - U.1 u) = -(Γ u ^ 2 * U.1 u)
    change deriv (deriv (fun u => 1 - U.1 u)) u + u⁻¹ * deriv (fun u => 1 - U.1 u) u =
      β * U.1 u * (1 + U.1 u) * (1 - U.1 u) - Γ u ^ 2 * U.1 u at hh
    linarith only [hh]
  · have hm := hmargin (U.1 u) (hφ u hu.le)
    have hp : 0 ≤ u⁻¹ * rateH := mul_nonneg (inv_nonneg.mpr (ha.trans hu).le) hrateH.le
    have hm' : d ≤ β * U.1 u * (1 + U.1 u) + u⁻¹ * rateH - rateH ^ 2 := by
      linarith only [hm, hp]
    have hΓ0 : 0 ≤ Γ u := mul_nonneg (div_nonneg (Nat.cast_nonneg n) (ha.trans hu).le)
      (hU.2.2.2.1 u (ha.trans hu)).2
    have hΓsq := sq_le_sq₀ hΓ0 (Real.exp_pos _).le |>.mpr (hmag u hu.le)
    have hexpsq : Real.exp (-rateG * (u - a)) ^ 2 = Real.exp (-(2 * rateG) * (u - a)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hexpsq] at hΓsq
    have hexp : Real.exp (-(2 * rateG) * (u - a)) ≤ Real.exp (-rateH * (u - a)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hrates (sub_nonneg.mpr hu.le)]
    calc
      Γ u ^ 2 * U.1 u ≤ Γ u ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hφ u hu.le).2
      _ ≤ Real.exp (-(2 * rateG) * (u - a)) := hΓsq
      _ ≤ Real.exp (-rateH * (u - a)) := hexp
      _ ≤ (d * (1 + 1 / d)) * Real.exp (-rateH * (u - a)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hdA
      _ = d * ((1 + 1 / d) * Real.exp (-rateH * (u - a))) := by ring
      _ ≤ (β * U.1 u * (1 + U.1 u) + u⁻¹ * rateH - rateH ^ 2) *
          ((1 + 1 / d) * Real.exp (-rateH * (u - a))) :=
        mul_le_mul_of_nonneg_right hm' (by positivity)

end GiantVortex.RadialExterior
end
