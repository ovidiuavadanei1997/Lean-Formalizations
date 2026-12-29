module

public import GiantVortex.LeftScalarFiniteWindowConvergence
public import GiantVortex.LeftScalarDifferenceTailTightness
public import GiantVortex.L2PairIntegral
import Mathlib.Tactic.Linarith

/-! Uniform convergence of the literal left scalar graph on a fixed half-line. -/

public section
open Set MeasureTheory
namespace GiantVortex.LeftScalarGraph

theorem exists_uniform_difference_tail_norm_small
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {L : ℝ} (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (β : J) (n : ℕ) (hn : N ≤ n)
        (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β.1 U)
        (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V),
        let R := radialMagneticRadius (by omega) β.1.property.1 hU hmin
        let V : ℝ → ℝ := fun η => (1 + η ^ 2) *
          ((if η < R then U.1 (R - η) else 0) - (interfaceOrbit β.1).1 (-η))
        let V₂ : ℝ → ℝ := fun η =>
          (if η < R then deriv (deriv U.1) (R - η) else 0) -
            deriv (deriv (interfaceOrbit β.1).1) (-η)
        MemLp V 2 (volume.restrict (Ioi L)) ∧ MemLp V₂ 2 (volume.restrict (Ioi L)) ∧
          (eLpNorm V 2 (volume.restrict (Ioi L))).toReal +
            (eLpNorm V₂ 2 (volume.restrict (Ioi L))).toReal < ε := by
  have htolerance : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨M, _hM, hLM, N₀, hN₀, htail⟩ :=
    exists_uniform_difference_tail_integral_small J hJ L (ε ^ 2 / 4) htolerance
  obtain ⟨N₁, _hN₁, hwindow⟩ :=
    exists_uniform_difference_window_integral_small J hJ hL hLM (ε ^ 2 / 4) htolerance
  refine ⟨max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro β n hn U hU hmin R V V₂
  have hm := difference_tail_memLp_of_minimum J hJ β (by omega : 2 ≤ n) hU hmin hL
  have hi : IntegrableOn (fun η => V η ^ 2 + V₂ η ^ 2) (Ioi L) := by
    simpa only [IntegrableOn, Pi.add_def] using hm.1.integrable_sq.add hm.2.integrable_sq
  have hsplit : (∫ η in Ioi L, V η ^ 2 + V₂ η ^ 2) =
      (∫ η in Ioc L M, V η ^ 2 + V₂ η ^ 2) + (∫ η in Ioi M, V η ^ 2 + V₂ η ^ 2) := by
    simpa only [Ioc_union_Ioi_eq_Ioi hLM] using setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hLM))
  have hsmall : (∫ η in Ioi L, V η ^ 2 + V₂ η ^ 2) < ε ^ 2 / 2 := by
    linarith only [hsplit, hwindow β n (by omega) U hU hmin,
      (htail β n (by omega) U hU hmin).2.2]
  exact ⟨hm.1, hm.2, IntervalCalculus.eLpNorm_pair_lt_of_integral_sq_lt hm.1 hm.2 hε hsmall⟩

end GiantVortex.LeftScalarGraph
end
