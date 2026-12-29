module

public import GiantVortex.RadialScalarTailMembership
public import GiantVortex.InterfaceScalarTailIntegral

/-! Every-degree membership of the exact two left scalar graph-difference fields. -/

public section
open Set MeasureTheory
namespace GiantVortex.LeftScalarGraph

theorem difference_tail_memLp_of_minimum (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (β : J) {n : ℕ} (hn : 2 ≤ n) {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β.1 U)
    (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V)
    {L : ℝ} (hL : 1 ≤ L) :
    let R := radialMagneticRadius hn β.1.property.1 hU hmin
    MemLp (fun η => (1 + η ^ 2) *
      ((if η < R then U.1 (R - η) else 0) - (interfaceOrbit β.1).1 (-η))) 2
        (volume.restrict (Ioi L)) ∧
    MemLp (fun η => (if η < R then deriv (deriv U.1) (R - η) else 0) -
      deriv (deriv (interfaceOrbit β.1).1) (-η)) 2 (volume.restrict (Ioi L)) := by
  obtain ⟨c, _, D, _, hi⟩ := InterfaceScalarTail.exists_uniform_scalar_tail_integral_bound J hJ
  have hr := RadialOrigin.scalar_tail_memLp_of_minimum hn β.1.property.1 hU hmin
    (zero_le_one.trans hL)
  simpa only [mul_sub, Pi.sub_def] using
    And.intro (hr.1.sub (hi β L hL).1) (hr.2.sub (hi β L hL).2.1)

end GiantVortex.LeftScalarGraph
end
