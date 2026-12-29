module

public import GiantVortex.RightTailCanonicalCoefficientLimits
public import GiantVortex.RightTailCanonicalParameterContinuity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! One global pair of actual positive leading families, continuous on the full
valid carrier and carrying common-gap uniform additive jets on every compact
parameter window. Families are chosen only after actual unique existence. -/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalCoefficients

open RightTailCanonicalInput RightTailCanonicalSharpForcing RightTailCoefficientAssembly
open RightTailCanonicalCoefficientLimits RightTailCanonicalParameterContinuity
local notation "P" => Ioo (0 : ℝ) 4

/-- Actual global weighted-limit families satisfy the convergent fixed-ray
formulas on every compact parameter window, with the same fixed endpoint 1. -/
theorem canonical_fixed_ray_formulas_of_limits (G H : P → ℝ)
    (hlim : ∀ beta : P,
      Tendsto (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 (G beta)) ∧
      Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 (H beta)))
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∀ beta ∈ J,
      IntegrableOn (fun y : ℝ => Real.exp (magneticRate * y) * gaugeForcing beta y) (Ici 1) ∧
      IntegrableOn (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * defectForcing beta y) (Ici 1) ∧
      G beta = Real.exp magneticRate * (magneticRate * (interfaceOrbit beta).2 1 - deriv (interfaceOrbit beta).2 1) / (2 * magneticRate) -
        (1 / (2 * magneticRate)) * (∫ y : ℝ in Ici 1, Real.exp (magneticRate * y) * gaugeForcing beta y) ∧
      H beta = Real.exp (Real.sqrt (2 * (beta : ℝ))) * (Real.sqrt (2 * (beta : ℝ)) * eta beta 1 - deriv (eta beta) 1) / (2 * Real.sqrt (2 * (beta : ℝ))) -
        (1 / (2 * Real.sqrt (2 * (beta : ℝ)))) *
          (∫ y : ℝ in Ici 1, Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * defectForcing beta y) := by
  obtain ⟨c, C, Q, hc, hC, _hQ, hbase⟩ := exists_uniform_coarse_scalar_bounds J hJ
  obtain ⟨k, hk, hforce⟩ := exists_uniform_forcing_gap J hJ
  obtain ⟨F, hF, hfb⟩ := hforce 0
  intro beta hbeta
  have hs := scalar_profiles_contDiff beta
  have hg := fixed_ray_formula_of_coarse_data_and_limit (mu := magneticRate) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num) : 0 < magneticRate) hc hC.le hk hF.le
    (hs.2.of_le (by norm_num)) (forcing_contDiff beta).1.continuous.continuousOn
    (fun y _ => (scalar_forcing_equations beta y).1)
    (fun y hy => (hbase beta hbeta y hy).1)
    (fun y hy => by simpa only [iteratedDeriv_zero] using (hfb ⟨beta, hbeta⟩ y hy).1)
    (hlim beta).1
  have he := fixed_ray_formula_of_coarse_data_and_limit (by norm_num)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) beta.property.1)) hc hC.le hk hF.le
    (hs.1.of_le (by norm_num)) (forcing_contDiff beta).2.continuous.continuousOn
    (fun y _ => (scalar_forcing_equations beta y).2)
    (fun y hy => (hbase beta hbeta y hy).2.1)
    (fun y hy => by simpa only [iteratedDeriv_zero] using (hfb ⟨beta, hbeta⟩ y hy).2)
    (hlim beta).2
  simpa only [mul_one] using And.intro hg.1 (And.intro he.1 (And.intro hg.2 he.2))

theorem canonical_coefficients_continuousOn_of_limits (G H : P → ℝ)
    (hlim : ∀ beta : P,
      Tendsto (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 (G beta)) ∧
      Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 (H beta)))
    (J : Set P) (hJ : IsCompact (closure J)) :
    ContinuousOn G J ∧ ContinuousOn H J := by
  obtain ⟨k, hk, hforce⟩ := exists_uniform_forcing_gap J hJ
  obtain ⟨F, hF, hfb⟩ := hforce 0
  have hv := fixed_point_jets_continuousOn J hJ 0 1 le_rfl
  have hd := fixed_point_jets_continuousOn J hJ 1 1 le_rfl
  simp only [iteratedDeriv_zero] at hv
  simp only [iteratedDeriv_one] at hd
  have hm : 0 < magneticRate := Real.sqrt_pos.mpr (by norm_num)
  have hmu : ContinuousOn (fun beta : P => Real.sqrt (2 * (beta : ℝ))) J :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_subtype_val)).continuousOn
  have hmupos (beta : P) : 0 < Real.sqrt (2 * (beta : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) beta.property.1)
  have hbg : ContinuousOn (fun beta : P =>
      Real.exp magneticRate * (magneticRate * (interfaceOrbit beta).2 1 - deriv (interfaceOrbit beta).2 1) / (2 * magneticRate)) J :=
    (continuousOn_const.mul ((continuousOn_const.mul hv.2).sub hd.2)).div_const (2 * magneticRate)
  have hbh : ContinuousOn (fun beta : P => Real.exp (Real.sqrt (2 * (beta : ℝ))) *
      (Real.sqrt (2 * (beta : ℝ)) * eta beta 1 - deriv (eta beta) 1) / (2 * Real.sqrt (2 * (beta : ℝ)))) J :=
    ((Real.continuous_exp.comp_continuousOn hmu).mul ((hmu.mul hv.1).sub hd.1)).div
      (continuousOn_const.mul hmu) (fun beta _ => ne_of_gt (mul_pos (by norm_num) (hmupos beta)))
  have hformula := canonical_fixed_ray_formulas_of_limits G H hlim J hJ
  constructor
  · apply RightTailCoefficientContinuity.continuousOn_coefficient_of_fixed_ray_formula
      hk hF.le continuousOn_const (fun _ _ => hm) hbg
      (fun s hs => (fixed_point_forcing_continuousOn J hJ s hs).1)
      (fun beta _ => (forcing_contDiff beta).1.continuous.continuousOn.aestronglyMeasurable measurableSet_Ici)
    · intro beta hbeta s hs
      simpa only [iteratedDeriv_zero] using (hfb ⟨beta, hbeta⟩ s hs).1
    · exact fun beta hbeta => (hformula beta hbeta).2.2.1
  · apply RightTailCoefficientContinuity.continuousOn_coefficient_of_fixed_ray_formula
      hk hF.le hmu (fun beta _ => hmupos beta) hbh
      (fun s hs => (fixed_point_forcing_continuousOn J hJ s hs).2)
      (fun beta _ => (forcing_contDiff beta).2.continuous.continuousOn.aestronglyMeasurable measurableSet_Ici)
    · intro beta hbeta s hs
      simpa only [iteratedDeriv_zero] using (hfb ⟨beta, hbeta⟩ s hs).2
    · exact fun beta hbeta => (hformula beta hbeta).2.2.2

/-- Compact neighborhoods inside the full open carrier turn the actual window
continuity into global continuity, without changing either coefficient family. -/
theorem canonical_coefficients_continuous_of_limits (G H : P → ℝ)
    (hlim : ∀ beta : P,
      Tendsto (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 (G beta)) ∧
      Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 (H beta))) :
    Continuous G ∧ Continuous H := by
  let : LocallyCompactSpace P := isOpen_Ioo.locallyCompactSpace
  have hlocal (beta : P) : ContinuousAt G beta ∧ ContinuousAt H beta := by
    obtain ⟨J, hJ, hnear⟩ := exists_compact_mem_nhds beta
    have hc : IsCompact (closure J) := by rw [hJ.isClosed.closure_eq];exact hJ
    have hh := canonical_coefficients_continuousOn_of_limits G H hlim J hc
    have hmem : beta ∈ J := mem_of_mem_nhds hnear
    exact ⟨(hh.1 beta hmem).continuousAt hnear, (hh.2 beta hmem).continuousAt hnear⟩
  exact ⟨continuous_iff_continuousAt.mpr (fun beta => (hlocal beta).1),
    continuous_iff_continuousAt.mpr (fun beta => (hlocal beta).2)⟩

/-- There is one global pair of strictly positive continuous actual leading
families, chosen after pointwise unique existence and before every parameter
window and derivative order. Their additive jets retain one common positive
forcing gap on each compactly contained parameter set. -/
theorem exists_global_positive_continuous_coefficients_and_additive_jets :
    ∃ G H : P → ℝ,
      (∀ beta : P, 0 < G beta ∧ 0 < H beta) ∧ Continuous G ∧ Continuous H ∧
      (∀ beta : P,
        Tendsto (fun y : ℝ => Real.exp (magneticRate * y) * (interfaceOrbit beta).2 y) atTop (𝓝 (G beta)) ∧
        Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (beta : ℝ)) * y) * eta beta y) atTop (𝓝 (H beta))) ∧
      (∀ J : Set P, IsCompact (closure J) →
        ∃ kappa : ℝ, 0 < kappa ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ beta ∈ J, ∀ y ≥ 1,
            |iteratedDeriv j (fun t => (interfaceOrbit beta).2 t - G beta * Real.exp (-magneticRate * t)) y| ≤
              C * Real.exp (-(magneticRate + kappa) * y) ∧
            |iteratedDeriv j (fun t => eta beta t - H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
              C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y)) := by
  classical
  let G : P → ℝ := fun beta => Classical.choose (canonical_positive_limits_unique beta).1
  let H : P → ℝ := fun beta => Classical.choose (canonical_positive_limits_unique beta).2
  have hG (beta : P) := (Classical.choose_spec (canonical_positive_limits_unique beta).1).1
  have hH (beta : P) := (Classical.choose_spec (canonical_positive_limits_unique beta).2).1
  have hlim := fun beta : P => And.intro (hG beta).2 (hH beta).2
  have hct := canonical_coefficients_continuous_of_limits G H hlim
  exact ⟨G, H, fun beta => ⟨(hG beta).1, (hH beta).1⟩, hct.1, hct.2, hlim,
    fun J hJ => canonical_uniform_additive_jets_of_limits G H hlim J hJ⟩

end GiantVortex.RightTailCanonicalCoefficients

end
