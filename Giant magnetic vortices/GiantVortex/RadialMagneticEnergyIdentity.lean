module

public import GiantVortex.RadialMagneticRadiusExistence
public import GiantVortex.PositiveEndpointFundamentalTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact magnetic-coupling identity from the minimizer equation and traces. -/

public section
open Set Filter Asymptotics MeasureTheory
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem product_tendsto_zero_of_negative_bounds {a g : ℝ → ℝ} {c : ℝ}
    (ha : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ a x)
    (hg : ∀ x ∈ Ioi (0 : ℝ), c ≤ g x ∧ g x ≤ 0)
    (haInf : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun x => a x * g x) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x => (-c) * a x)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha x hx),
      abs_of_nonpos (hg x hx).2]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (neg_le_neg (hg x hx).1) (ha x hx)
  · simpa only [mul_zero] using (tendsto_const_nhds (x := -c)).mul haInf

theorem magnetic_coupling_identity_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    (∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * deriv U.2 r ^ 2 + (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2) =
      (n : ℝ) ^ 2 / R ^ 2 := by
  obtain ⟨haC, hdg⟩ := RadialVariation.magnetic_regularity_of_minimum (by omega) hU hmin
  obtain ⟨hg, hgnonpos, _⟩ := magnetic_monotonicity_of_minimum (by omega) hU hmin
  have hflux := weighted_deriv_limit_of_radius hn hβ hU hmin hR hE
  let F := fun r : ℝ => (n : ℝ) ^ 2 / 2 * (U.2 r * (r⁻¹ * deriv U.2 r))
  let d := fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * deriv U.2 r ^ 2 +
    (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2
  have hFd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (d x) x := by
    intro x hx
    have hda := ((haC.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    convert (hda.fun_mul (hdg x hx)).const_mul ((n : ℝ) ^ 2 / 2) using 1
    dsimp [d]
    field_simp [ne_of_gt hx]
  obtain ⟨_, _, _, hnonneg, _, ha0, _, haInf, hM, _, hC, _⟩ := hU
  have hFi : IntegrableOn d (Ioi 0) := hM.add hC
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (-(n : ℝ) ^ 2 / R ^ 2)) := by
    convert (tendsto_const_nhds (x := (n : ℝ) ^ 2 / 2)).mul (ha0.mul hflux) using 1
    ring
  have hFInf : Tendsto F atTop (𝓝 0) := by
    have h := product_tendsto_zero_of_negative_bounds (fun x hx => (hnonneg x hx).2)
      (fun x hx => ⟨zero_limit_le_of_monotone hg hflux hx, hgnonpos x hx⟩) haInf
    simpa only [mul_zero] using (tendsto_const_nhds (x := (n : ℝ) ^ 2 / 2)).mul h
  simpa only [zero_sub, neg_div, neg_neg] using
    RadialOrigin.integral_positive_derivative_eq hFd hFi hF0 hFInf

theorem magnetic_energy_le_total_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    (n : ℝ) ^ 2 / R ^ 2 ≤ radialEnergy n β U := by
  rw [← magnetic_coupling_identity_of_minimum hn hβ hU hmin hR hE]
  have htotal := RadialVariation.admissible_energy_integrable hU
  obtain ⟨_, _, _, _, _, _, _, _, hM, _, hC, _⟩ := hU
  apply integral_mono_ae (hM.add hC) htotal
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hG : 0 ≤ r * deriv U.1 r ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have hP : 0 ≤ β / 2 * r * (1 - U.1 r ^ 2) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hβ.le (by norm_num)) hr.le) (sq_nonneg _)
  simp only [Pi.add_apply]
  linarith only [hG, hP]

end GiantVortex.RadialMagnetic
end
