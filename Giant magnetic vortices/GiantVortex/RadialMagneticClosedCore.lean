module

public import GiantVortex.RadialMagneticDefectMonotonicity
public import GiantVortex.RadialMagneticOriginJet
public import GiantVortex.NonnegativeRayMonotonicity
public import GiantVortex.NonnegativeEndpointSupremum
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Actual origin jets and the separate magnetic closed-core suprema. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

/-- The genuine right derivative at zero extends the positive-ray defect
monotonicity to the entire physical closed ray. -/
theorem magnetic_remainder_closed_monotonicity_of_minimum
    {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha0 : U.2 0 = 1) :
    let R := radialMagneticRadius hn hβ hU hmin
    let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
    HasDerivWithinAt q 0 (Ici 0) 0 ∧
      (∀ r ∈ Ici (0 : ℝ), 0 ≤ q r ∧ 0 ≤ derivWithin q (Ici 0) r) ∧
      MonotoneOn q (Ici 0) ∧ MonotoneOn (derivWithin q (Ici 0)) (Ici 0) := by
  let R := radialMagneticRadius hn hβ hU hmin
  let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
  have hp := magnetic_remainder_monotonicity_of_minimum hn hβ hU hmin
  have hj : HasDerivWithinAt q 0 (Ici 0) 0 := RadialOrigin.magnetic_remainder_hasDerivWithinAt_zero_of_minimum hn hβ hU hmin ha0
  have hq0 : q 0 = 0 := by simp only [q, ha0, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, sub_self]
  have hd0 : derivWithin q (Ici 0) 0 = 0 := hj.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hdpos : ∀ r ∈ Ioi (0 : ℝ), derivWithin q (Ici 0) r = deriv q r := fun r hr => derivWithin_of_mem_nhds (Ici_mem_nhds hr)
  have hqd := ClosedRay.nonnegative_monotoneOn_Ici_of_Ioi hq0 (fun r hr => (hp.1 r hr).1) hp.2.1
  have hdnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ derivWithin q (Ici 0) r := fun r hr => (hdpos r hr).symm ▸ (hp.1 r hr).2
  have hdmono : MonotoneOn (derivWithin q (Ici 0)) (Ioi 0) := fun x hx y hy hxy => by simpa only [hdpos x hx, hdpos y hy] using hp.2.2 hx hy hxy
  have hdd := ClosedRay.nonnegative_monotoneOn_Ici_of_Ioi hd0 hdnonneg hdmono
  exact ⟨hj, fun r hr => ⟨hqd.1 r hr, hdd.1 r hr⟩, hqd.2, hdd.2⟩

/-- Each magnetic supremum image is separately bounded and nonempty, and
its supremum is exactly the corresponding right-endpoint value. -/
theorem magnetic_remainder_closed_suprema_of_minimum
    {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha0 : U.2 0 = 1) :
    let R := radialMagneticRadius hn hβ hU hmin
    let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
    ∀ L : ℝ, 0 ≤ L →
      BddAbove ((fun r => |q r|) '' Icc 0 L) ∧
      BddAbove ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L) ∧
      ((fun r => |q r|) '' Icc 0 L).Nonempty ∧
      ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L).Nonempty ∧
      sSup ((fun r => |q r|) '' Icc 0 L) = q L ∧
      sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L) = derivWithin q (Ici 0) L := by
  let R := radialMagneticRadius hn hβ hU hmin
  let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
  have hc := magnetic_remainder_closed_monotonicity_of_minimum hn hβ hU hmin ha0
  change ∀ L : ℝ, 0 ≤ L → BddAbove ((fun r => |q r|) '' Icc 0 L) ∧ BddAbove ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L) ∧ ((fun r => |q r|) '' Icc 0 L).Nonempty ∧ ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L).Nonempty ∧ sSup ((fun r => |q r|) '' Icc 0 L) = q L ∧ sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 L) = derivWithin q (Ici 0) L
  intro L hL
  have hq := ClosedRay.abs_image_Icc_sup_eq_endpoint hL (fun r hr => (hc.2.1 r hr.1).1) (hc.2.2.1.mono (fun r hr => hr.1))
  have hd := ClosedRay.abs_image_Icc_sup_eq_endpoint hL (fun r hr => (hc.2.1 r hr.1).2) (hc.2.2.2.mono (fun r hr => hr.1))
  exact ⟨hq.1, hd.1, hq.2.1, hd.2.1, hq.2.2, hd.2.2⟩

end GiantVortex.RadialCore
end
