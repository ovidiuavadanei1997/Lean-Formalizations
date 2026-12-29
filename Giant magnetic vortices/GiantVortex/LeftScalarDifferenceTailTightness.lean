module

public import GiantVortex.RadialScalarTailTightness
public import GiantVortex.InterfaceScalarTailIntegral
public import GiantVortex.ScalarGraphDifferenceIntegral
import Mathlib.Tactic.Linarith

/-! Uniform tail smallness of the literal zero-extended radial-minus-interface scalar graph. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.LeftScalarGraph

theorem exists_uniform_difference_tail_integral_small
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (M₀ ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ M₀ ≤ M ∧ ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (β : J) (n : ℕ) (hn : N ≤ n)
        (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β.1 U)
        (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V),
        let R := radialMagneticRadius (by omega) β.1.property.1 hU hmin
        let V : ℝ → ℝ := fun η => (1 + η ^ 2) *
          ((if η < R then U.1 (R - η) else 0) - (interfaceOrbit β.1).1 (-η))
        let V₂ : ℝ → ℝ := fun η =>
          (if η < R then deriv (deriv U.1) (R - η) else 0) -
            deriv (deriv (interfaceOrbit β.1).1) (-η)
        MemLp V 2 (volume.restrict (Ioi M)) ∧
          MemLp V₂ 2 (volume.restrict (Ioi M)) ∧
          (∫ η in Ioi M, V η ^ 2 + V₂ η ^ 2) < ε := by
  obtain ⟨c, hc, D, _, hinterface⟩ :=
    InterfaceScalarTail.exists_uniform_scalar_tail_integral_bound J hJ
  have hlim : Tendsto (fun M : ℝ => D * Real.exp (-c * M ^ 2)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one, Real.rpow_one] using
      RadialOrigin.tendsto_pow_mul_moving_gaussian D 0 hc zero_lt_one
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (show 0 < ε / 4 by linarith only [hε]))
  obtain ⟨b, a, hb, _, _, hbJ⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨M, hM1, hM, N, hN, hradial⟩ := RadialOrigin.exists_uniform_scalar_tail_integral_small
    b hb (max K M₀) (ε / 4) (by linarith only [hε])
  refine ⟨M, hM1, (le_max_right K M₀).trans hM, N, hN, ?_⟩
  intro β n hn U hU hmin R V V₂
  have hr := hradial n hn (β.1 : ℝ) (hbJ β.1 (subset_closure β.property))
    β.1.property.2.le U hU hmin
  have hi := hinterface β M hM1
  have hd := IntervalCalculus.scalar_graph_difference_integral_le hr.1 hr.2.1 hi.1 hi.2.1
  have hsmall := add_lt_add
    (mul_lt_mul_of_pos_left hr.2.2 (by norm_num : (0 : ℝ) < 2))
    (mul_lt_mul_of_pos_left (hi.2.2.trans_lt (hK M ((le_max_left K M₀).trans hM)))
      (by norm_num : (0 : ℝ) < 2))
  simpa only [V, V₂, mul_sub] using And.intro hd.1 (And.intro hd.2.1
    ((hd.2.2.trans_lt hsmall).trans_eq (by ring : 2 * (ε / 4) + 2 * (ε / 4) = ε)))

end GiantVortex.LeftScalarGraph
end
