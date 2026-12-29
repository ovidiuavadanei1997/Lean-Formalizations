module

public import GiantVortex.RightTailCoefficientAssembly
public import GiantVortex.RightTailCanonicalSharpForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual canonical positive weighted limits and their same-family uniform
additive jets. No source-facing asymptotic conclusion is an input. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalCoefficientLimits

open RightTailCanonicalInput RightTailCanonicalSharpForcing RightTailCoefficientAssembly
local notation "P" => Ioo (0 : ℝ) 4

/-- Each actual canonical scalar profile has exactly one strictly positive
weighted leading limit, before any global family is chosen. -/
theorem canonical_positive_limits_unique (beta : P) :
    (∃! A : ℝ, 0 < A ∧ Tendsto
      (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 A)) ∧
    (∃! A : ℝ, 0 < A ∧ Tendsto
      (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 A)) := by
  let J : Set P := {beta}
  have hJ : IsCompact (closure J) := by
    dsimp only [J]
    rw [closure_singleton]
    exact isCompact_singleton
  let b : J := ⟨beta, rfl⟩
  obtain ⟨c, C, Q, hc, hC, _hQ, hbase⟩ := exists_uniform_coarse_scalar_bounds J hJ
  obtain ⟨k, hk, hforce⟩ := exists_uniform_forcing_gap J hJ
  obtain ⟨F, hF, hfb⟩ := hforce 0
  have hs := scalar_profiles_contDiff beta
  have hsign := scalar_signs beta 1
  have hbb := hbase beta b.property
  constructor
  · apply existsUnique_positive_limit_of_coarse_data (by norm_num)
      (Real.sqrt_pos.mpr (by norm_num) : 0 < magneticRate) hc hC.le hk hF.le
      (hs.2.of_le (by norm_num)) (forcing_contDiff beta).1.continuous.continuousOn
      (fun y _ => (scalar_forcing_equations beta y).1)
      (fun y hy => (hbb y hy).1)
    · intro y hy
      simpa only [iteratedDeriv_zero, magneticRate, b] using (hfb b y hy).1
    · exact hsign.2.2.1
    · exact hsign.2.2.2.2
    · exact fun y _ => (forcing_neg beta y).1.le
  · apply existsUnique_positive_limit_of_coarse_data (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) beta.property.1)) hc hC.le hk hF.le
      (hs.1.of_le (by norm_num)) (forcing_contDiff beta).2.continuous.continuousOn
      (fun y _ => (scalar_forcing_equations beta y).2)
      (fun y hy => (hbb y hy).2.1)
    · intro y hy
      simpa only [iteratedDeriv_zero] using (hfb b y hy).2
    · exact hsign.1
    · exact hsign.2.2.2.1
    · exact fun y _ => (forcing_neg beta y).2.le

/-- Any global families with the actual weighted limits inherit every uniform
additive jet estimate. Local coefficient witnesses are identified with these
same families by uniqueness of the limits inside the generic scalar adapter. -/
theorem canonical_uniform_additive_jets_of_limits (G H : P → ℝ)
    (hlim : ∀ beta : P,
      Tendsto (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 (G beta)) ∧
      Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 (H beta)))
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ beta ∈ J, ∀ y ≥ 1,
        |iteratedDeriv j (fun t => (interfaceOrbit beta).2 t - G beta * Real.exp (-magneticRate * t)) y| ≤
          C * Real.exp (-(magneticRate + kappa) * y) ∧
        |iteratedDeriv j (fun t => eta beta t - H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
          C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y) := by
  obtain ⟨c, C, Q, hc, hC, _hQ, hbase⟩ := exists_uniform_coarse_scalar_bounds J hJ
  obtain ⟨k, hk, hforce⟩ := exists_uniform_forcing_gap J hJ
  obtain ⟨lower, upper, hl, _hlu, hu, hmass⟩ :=
    RightTailParameterBounds.exists_uniform_defect_rate_margins J hJ
  change upper < 2 * magneticRate at hu
  have hm : 0 < magneticRate := Real.sqrt_pos.mpr (by norm_num)
  have hM : 1 ≤ 2 * magneticRate + 1 := by linarith only [hm]
  have hlm : 0 < min magneticRate lower := lt_min hm hl
  have hmassG (beta : J) : min magneticRate lower ≤ magneticRate ∧ magneticRate ≤ 2 * magneticRate + 1 :=
    ⟨min_le_left _ _, by linarith only [hm]⟩
  have hmassH (beta : J) : min magneticRate lower ≤ Real.sqrt (2 * (beta : ℝ)) ∧
      Real.sqrt (2 * (beta : ℝ)) ≤ 2 * magneticRate + 1 := by
    have hb := hmass (beta : P) (subset_closure beta.property)
    exact ⟨(min_le_right _ _).trans hb.1, by linarith only [hb.2, hu]⟩
  have hg := exists_uniform_additive_jets_of_limits
    (fun beta : J => (interfaceOrbit (beta : P)).2) (fun beta : J => gaugeForcing (beta : P))
    (fun _ : J => magneticRate) (fun beta : J => G (beta : P))
    (by norm_num) hc hC.le hk hlm hM hmassG
    (fun beta => (scalar_profiles_contDiff (beta : P)).2)
    (fun beta => (forcing_contDiff (beta : P)).1)
    (fun beta => funext fun y => (scalar_forcing_equations (beta : P) y).1)
    (fun beta y hy => (hbase (beta : P) beta.property y hy).1)
    (by
      intro j
      obtain ⟨F, hF, hfb⟩ := hforce j
      exact ⟨F, hF, fun beta y hy => (hfb beta y hy).1⟩)
    (fun beta => (hlim (beta : P)).1)
  have he := exists_uniform_additive_jets_of_limits
    (fun beta : J => eta (beta : P)) (fun beta : J => defectForcing (beta : P))
    (fun beta : J => Real.sqrt (2 * (beta : ℝ))) (fun beta : J => H (beta : P))
    (by norm_num) hc hC.le hk hlm hM hmassH
    (fun beta => (scalar_profiles_contDiff (beta : P)).1)
    (fun beta => (forcing_contDiff (beta : P)).2)
    (fun beta => funext fun y => (scalar_forcing_equations (beta : P) y).2)
    (fun beta y hy => (hbase (beta : P) beta.property y hy).2.1)
    (by
      intro j
      obtain ⟨F, hF, hfb⟩ := hforce j
      exact ⟨F, hF, fun beta y hy => (hfb beta y hy).2⟩)
    (fun beta => (hlim (beta : P)).2)
  refine ⟨k, hk, ?_⟩
  intro j
  obtain ⟨A, hA, ha⟩ := hg j
  obtain ⟨B, hB, hb⟩ := he j
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro beta hbeta y hy
  exact ⟨(ha ⟨beta, hbeta⟩ y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hB]) (Real.exp_pos _).le),
    (hb ⟨beta, hbeta⟩ y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (Real.exp_pos _).le)⟩

end GiantVortex.RightTailCanonicalCoefficientLimits

end
