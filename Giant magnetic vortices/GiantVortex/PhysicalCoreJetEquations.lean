module

public import GiantVortex.PhysicalCoreJetEquationsRaw
public import GiantVortex.IntervalJetCalculus
public import GiantVortex.NonlinearLeftSourceMaps

/-! Literal within equations of the clamped physical jet velocities, including
both closed endpoints. The only jet premises identify their actual physical
values and first derivatives; the differential equations are produced here. -/

public section
open Set
namespace GiantVortex.RadialCore
open IntervalC1 NonlinearLeft

theorem physical_core_jets_within_equations {n : ℕ} {β R K T : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hKT : K < T) (hTR : T < R) (φ H : Jet K T)
    (G : C(Icc K T, ℝ))
    (hG : ∀ x, G x = (n : ℝ) / (R - x) - n * (R - x) / R ^ 2) :
    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
    let Hph : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
      ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)
    (∀ x : Icc K T, value φ x = Φ x ∧ velocity φ x = deriv Φ x ∧
      value H x = Hph x ∧ velocity H x = deriv Hph x) →
    ∀ x : Icc K T,
      HasDerivWithinAt (IccExtend hKT.le (velocity φ))
        (velocity φ x / (R - x) + ((G x) ^ 2 - β) * value φ x +
          scalarSourceMap β G (value φ) (value H) x) (Icc K T) (x : ℝ) ∧
      HasDerivWithinAt (IccExtend hKT.le (velocity H))
        (velocity H x / (R - x) + value H x / (R - x) ^ 2 +
          magneticSourceMap G (value φ) (value H) x) (Icc K T) (x : ℝ) := by
  intro Φ Hph hrep x
  have hraw := physical_core_hasDerivAt_derivatives hn hU hmin (x.property.2.trans_lt hTR)
  have hs : HasDerivWithinAt (deriv Φ)
      (velocity φ x / (R - x) + ((G x) ^ 2 - β) * value φ x +
        scalarSourceMap β G (value φ) (value H) x) (Icc K T) (x : ℝ) := by
    rw [scalarSourceMap_apply, hG, (hrep x).2.1, (hrep x).1, (hrep x).2.2.1]
    exact hraw.1.hasDerivWithinAt
  have hm : HasDerivWithinAt (deriv Hph)
      (velocity H x / (R - x) + value H x / (R - x) ^ 2 +
        magneticSourceMap G (value φ) (value H) x) (Icc K T) (x : ℝ) := by
    rw [magneticSourceMap_apply, hG, (hrep x).2.2.2, (hrep x).2.2.1, (hrep x).1]
    exact hraw.2.hasDerivWithinAt
  exact ⟨hs.congr_of_mem (fun y hy => (IccExtend_of_mem hKT.le (velocity φ) hy).trans
    (hrep ⟨y, hy⟩).2.1) x.property,
    hm.congr_of_mem (fun y hy => (IccExtend_of_mem hKT.le (velocity H) hy).trans
      (hrep ⟨y, hy⟩).2.2.2) x.property⟩

end GiantVortex.RadialCore
end
