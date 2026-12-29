module
public import GiantVortex.Frozen.CoreClearingOutV1
public import GiantVortex.Frozen.RadialMinimizerExistenceV1
public import GiantVortex.RadialBoundedCouplingEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith

public section
open Filter Set GiantVortex
open scoped Topology
namespace GiantVortex.Threshold

/-- At each single admissible radius larger than both cutoffs, movingGamma
cannot hold simultaneously for all exponents with the same constants. -/
theorem threshold_obstruction {n : ℕ} (hn : 0 < n) {β R L : ℝ} (hR : 1 < R)
    (hL : L < R) {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (b c C : ℝ) :
    ¬ (∀ α : Ioo (0 : ℝ) 1, ∀ η ∈ Icc L (R ^ (α : ℝ)),
        |(n : ℝ) / (R - η) * U.2 (R - η) - b * η| ≤
          C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η))) := by
  intro h
  have hr : 0 < R := zero_lt_one.trans hR
  have ha : Tendsto U.2 (𝓝[>] (0:ℝ)) (𝓝 1) := hU.2.2.2.2.2.1
  have he : Tendsto (fun α : ℝ => R ^ α) (𝓝[<] 1) (𝓝 R) := by
    simpa only [Real.rpow_one] using
      (Real.continuousAt_const_rpow (a := R) (b := 1) hr.ne').continuousWithinAt
        (s := Iio 1) |>.tendsto
  have hu : Tendsto (fun α : ℝ => R - R ^ α) (𝓝[<] 1) (𝓝 (0:ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := R)).sub he
  have hp : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < R - R ^ α := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt hR (show α < 1 from hα))
  have hu' : Tendsto (fun α : ℝ => R - R ^ α) (𝓝[<] 1) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hp⟩
  let B := fun η : ℝ => C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) + b * η
  have hc : ContinuousAt B R := by
    unfold B
    fun_prop (disch := positivity)
  have hl : Tendsto (fun α : ℝ => (n : ℝ) * U.2 (R - R ^ α)) (𝓝[<] 1) (𝓝 (n : ℝ)) := by
    simpa only [mul_one, Function.comp_def] using (tendsto_const_nhds (x := (n : ℝ))).mul (ha.comp hu')
  have hh : ∀ᶠ α : ℝ in 𝓝[<] 1, (n : ℝ) * U.2 (R - R ^ α) ≤ B (R ^ α) * (R - R ^ α) := by
    filter_upwards [hp, self_mem_nhdsWithin, he.eventually (eventually_gt_nhds hL),
      (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with α huα hα ht h₀
    have hh := (abs_le.mp (h ⟨α,h₀,hα⟩ (R ^ α) ⟨ht.le,le_rfl⟩)).2
    apply (div_le_iff₀ huα).mp
    rw [mul_div_right_comm]
    exact sub_le_iff_le_add.mp hh
  have hbad := le_of_tendsto_of_tendsto hl ((hc.tendsto.comp he).mul hu) hh
  rw [mul_zero] at hbad
  exact (not_le_of_gt (Nat.cast_pos.mpr hn : (0:ℝ) < n)) hbad

/-- The obstruction occurs for actual minimizing vortices of arbitrarily high
degree, already on the singleton coupling interval {1}. -/
theorem no_common_threshold (N : ℕ) (L c C : ℝ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ hn : 2 ≤ n,
      ∃ U : (ℝ → ℝ) × (ℝ → ℝ), ∃ hU : RadialAdmissible n 1 U,
      ∃ hmin : (∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V),
      let R := radialMagneticRadius hn zero_lt_one hU hmin
      ¬ (∀ α : Ioo (0 : ℝ) 1, ∀ η ∈ Icc L (R ^ (α : ℝ)),
        |(n : ℝ) / (R - η) * U.2 (R - η) - 2 * (n : ℝ) / R^2 * η| ≤
          C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η))) := by
  obtain ⟨d,hd,lower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le 1 zero_le_one
  obtain ⟨m,hm⟩ := exists_nat_gt ((max 1 L)^2 / d)
  let n := max 2 (max N m)
  have hn : 2 ≤ n := le_max_left _ _
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnm : m ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨U,hU,hmin⟩ := (radial_minimizer_exists n (by omega) 1 zero_lt_one).1
  let R := radialMagneticRadius hn zero_lt_one hU hmin
  have hr := (radialMagneticRadius_characterization hn zero_lt_one hU hmin R).mpr rfl
  have scale := lower n hn 1 zero_lt_one le_rfl U hU hmin R hr.1 hr.2
  have hs : (max 1 L)^2 < R^2 := by
    have hg := (div_lt_iff₀ hd).mp (hm.trans_le (Nat.cast_le.mpr hnm))
    rw [mul_comm (n : ℝ)] at hg
    exact hg.trans_le scale
  have hx : max 1 L < R := (sq_lt_sq₀ (zero_le_one.trans (le_max_left _ _)) hr.1.le).mp hs
  refine ⟨n,hnN,hn,U,hU,hmin,?_⟩
  exact threshold_obstruction (by omega) ((le_max_left _ _).trans_lt hx)
    ((le_max_right _ _).trans_lt hx) hU _ _ _

/-- All seven conclusions use a common threshold for every exponent bounded
by a fixed exponent a below one. Only the degree threshold may depend on a. -/
theorem uniform_below_fixed_exponent :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L c C : ℝ, 0 < L ∧ 0 < c ∧ 0 < C ∧
      ∀ a : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Φ := fun η => U.1 (R - η)
        let Γ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
        let q := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        let b := 2 * (n : ℝ) / R ^ 2
        ∀ α : ℝ, 0 < α → α ≤ (a:ℝ) → ∀ η ∈ Icc L (R ^ α),
          Φ η + |deriv Φ η| / (1 + η) ≤ C * Real.exp (-c * η ^ 2) ∧
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R ∧
          |Γ η - b * η| ≤ C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ∧
          |deriv Γ η - b| ≤ C * (η / R + Real.exp (-c * η ^ 2)) ∧
          |deriv (deriv Γ) η| ≤ C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) := by
  intro J hJ hconn
  obtain ⟨L,hL,c,hc,C,hC,h⟩ := core_clearing_out J hJ hconn
  refine ⟨max 2 L,c,C,hL.trans_le (le_max_right _ _),hc,hC,?_⟩
  intro a
  obtain ⟨N,hN,bound⟩ := h a
  refine ⟨N,hN,?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
  have hr := (radialMagneticRadius_characterization (hN.trans hn) β.property hU hmin R).mpr rfl
  dsimp only
  intro α hα hαa η hη
  have hR : 1 ≤ R := by
    by_contra! hsmall
    have h2 : (2:ℝ) ≤ R ^ α := (le_max_left 2 L).trans (hη.1.trans hη.2)
    linarith only [h2,Real.rpow_le_one hr.1.le hsmall.le hα.le]
  exact bound β hβ n hn U hU hmin η
    ⟨(le_max_right 2 L).trans hη.1,hη.2.trans (Real.rpow_le_rpow_of_exponent_le hR hαa)⟩

end GiantVortex.Threshold
end
#print axioms GiantVortex.Threshold.threshold_obstruction
#print axioms GiantVortex.Threshold.no_common_threshold
#print axioms GiantVortex.Threshold.uniform_below_fixed_exponent
