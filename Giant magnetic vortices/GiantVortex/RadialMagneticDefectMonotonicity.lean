module

public import GiantVortex.RadialExactVolterra
public import GiantVortex.RadialSharpMagneticBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive-ray magnetic defect signs and monotonicity from the exact Volterra
formula and the increasing weighted magnetic flux. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

/-- The actual canonical magnetic defect and its actual derivative are
nonnegative and increasing on the positive ray. -/
theorem magnetic_remainder_monotonicity_of_minimum
    {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    let R := radialMagneticRadius hn hβ hU hmin
    let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
    (∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r ∧ 0 ≤ deriv q r) ∧
      MonotoneOn q (Ioi 0) ∧ MonotoneOn (deriv q) (Ioi 0) := by
  let R := radialMagneticRadius hn hβ hU hmin
  let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
  change (∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r ∧ 0 ≤ deriv q r) ∧ MonotoneOn q (Ioi 0) ∧ MonotoneOn (deriv q) (Ioi 0)
  have hchar := (radialMagneticRadius_characterization hn hβ hU hmin R).mpr rfl
  have ha := (RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin).1
  have hda : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ U.2 r := fun r hr => (ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hdq : ∀ r ∈ Ioi (0 : ℝ), deriv q r = deriv U.2 r + 2 * r / R ^ 2 := fun r hr => deriv_magnetic_remainder (hda r hr)
  have hvol : ∀ r ∈ Ioi (0 : ℝ), deriv q r = 2 * r * ∫ s in (0 : ℝ)..r, U.2 s * U.1 s ^ 2 / s := fun r hr => (hdq r hr).trans (magnetic_remainder_derivative_volterra_of_minimum hn hβ hU hmin hchar.1 hchar.2 hr)
  have hlow := RadialMagnetic.lower_parabola_of_minimum hn hβ hU hmin hchar.1 hchar.2
  have hq : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r := fun r hr => sub_nonneg.mpr ((le_max_left _ _).trans (hlow r hr))
  have hg := (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega : 1 ≤ n) hU hmin).1
  have hsource : ∀ s : ℝ, 0 ≤ s → 0 ≤ U.2 s * U.1 s ^ 2 / s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · simp only [div_zero, le_refl]
    · exact div_nonneg (mul_nonneg (hU.2.2.2.1 s hs).2 (sq_nonneg _)) hs.le
  have hdnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv q r := fun r hr => (hvol r hr).symm ▸ mul_nonneg (mul_nonneg (by norm_num) hr.le) (intervalIntegral.integral_nonneg hr.le (fun s hs => hsource s hs.1))
  let H : ℝ → ℝ := fun r => r⁻¹ * deriv U.2 r + 2 / R ^ 2
  have hproduct : ∀ r ∈ Ioi (0 : ℝ), deriv q r = r * H r := by
    intro r hr
    rw [hdq r hr]
    dsimp only [H]
    field_simp [hr.ne']
  have hH : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ H r := fun r hr => nonneg_of_mul_nonneg_right ((hproduct r hr) ▸ hdnonneg r hr) hr
  have hHmono : MonotoneOn H (Ioi 0) := fun x hx y hy hxy => add_le_add (hg hx hy hxy) le_rfl
  have hqdiff : DifferentiableOn ℝ q (Ioi 0) := fun r hr => ((hda r hr).sub ((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_id.pow 2).div_const (R ^ 2)))).differentiableWithinAt
  refine ⟨fun r hr => ⟨hq r hr, hdnonneg r hr⟩, monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) hqdiff.continuousOn (hqdiff.mono interior_subset) (fun r hr => hdnonneg r (interior_subset hr)), ?_⟩
  intro x hx y hy hxy
  rw [hproduct x hx, hproduct y hy]
  exact mul_le_mul hxy (hHmono hx hy hxy) (hH x hx) hy.le

end GiantVortex.RadialCore
end
