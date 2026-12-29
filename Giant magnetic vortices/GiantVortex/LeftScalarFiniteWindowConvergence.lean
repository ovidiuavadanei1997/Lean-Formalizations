module

public import GiantVortex.RadialUniformScalarSecondConvergence
public import GiantVortex.LeftScalarDifferenceMembership
public import GiantVortex.FiniteIntervalSquareBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal left scalar graph converges on each fixed finite interval. -/

public section
open Set MeasureTheory
namespace GiantVortex.LeftScalarGraph

theorem exists_uniform_difference_window_integral_small
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {L M : ℝ} (hL : 1 ≤ L) (hLM : L ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 5 ≤ N,
      ∀ (β : J) (n : ℕ) (hn : N ≤ n)
        (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β.1 U)
        (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V),
        let R := radialMagneticRadius (by omega) β.1.property.1 hU hmin
        let V : ℝ → ℝ := fun η => (1 + η ^ 2) *
          ((if η < R then U.1 (R - η) else 0) - (interfaceOrbit β.1).1 (-η))
        let V₂ : ℝ → ℝ := fun η =>
          (if η < R then deriv (deriv U.1) (R - η) else 0) -
            deriv (deriv (interfaceOrbit β.1).1) (-η)
        (∫ η in Ioc L M, V η ^ 2 + V₂ η ^ 2) < ε := by
  let A : ℝ := (M - L) * ((1 + M ^ 2) ^ 2 + 1)
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hLM) (by positivity)
  obtain ⟨δ, hδ, hδsmall⟩ := exists_between
    (lt_min zero_lt_one (div_pos hε (add_pos_of_nonneg_of_pos hA zero_lt_one)))
  obtain ⟨N, hN, hwindow⟩ := RadialCompactness.exists_uniform_scalar_second_cutoff
    J hJ M (zero_le_one.trans (hL.trans hLM)) δ hδ
  refine ⟨N, hN, ?_⟩
  intro β n hn U hU hmin R V V₂
  obtain ⟨hMR, hpoint⟩ := hwindow β n hn U hU hmin
  have hp : ∀ η ∈ Ioc L M,
      |U.1 (R - η) - (interfaceOrbit β.1).1 (-η)| ≤ δ ∧
      |deriv (deriv U.1) (R - η) - deriv (deriv (interfaceOrbit β.1).1) (-η)| ≤ δ :=
    fun η hη => ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans
      (hpoint η ⟨(zero_le_one.trans hL).trans hη.1.le, hη.2⟩).le,
      (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hpoint η ⟨(zero_le_one.trans hL).trans hη.1.le, hη.2⟩).le⟩
  have hV : ∀ η ∈ Ioc L M, |V η| ≤ (1 + M ^ 2) * δ := fun η hη => by
    simpa only [V, ite_eq_left (show η < R from hη.2.trans_lt hMR), abs_mul,
      abs_of_nonneg (show 0 ≤ 1 + η ^ 2 by positivity)] using
      mul_le_mul (add_le_add le_rfl
        (pow_le_pow_left₀ ((zero_le_one.trans hL).trans hη.1.le) hη.2 2))
          (hp η hη).1 (abs_nonneg _) (by positivity : 0 ≤ 1 + M ^ 2)
  have hV₂ : ∀ η ∈ Ioc L M, |V₂ η| ≤ δ := fun η hη => by
    simpa only [V₂, ite_eq_left (show η < R from hη.2.trans_lt hMR)] using (hp η hη).2
  have hm := difference_tail_memLp_of_minimum J hJ β (by omega : 2 ≤ n) hU hmin hL
  have hi : (∫ η in Ioc L M, V η ^ 2 + V₂ η ^ 2) ≤ A * δ ^ 2 := by
    rw [integral_add (IntegrableOn.mono_set hm.1.integrable_sq Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hm.2.integrable_sq Ioc_subset_Ioi_self)]
    exact (add_le_add (IntervalCalculus.integral_sq_Ioc_le_of_bound hLM (by positivity) hV)
      (IntervalCalculus.integral_sq_Ioc_le_of_bound hLM hδ.le hV₂)).trans_eq (by ring)
  nlinarith only [hi, hδ,
    mul_nonneg hA (mul_nonneg hδ.le (sub_nonneg.mpr (hδsmall.trans_le (min_le_left _ _)).le)),
    (lt_div_iff₀ (add_pos_of_nonneg_of_pos hA zero_lt_one)).mp
      (hδsmall.trans_le (min_le_right _ _))]

end GiantVortex.LeftScalarGraph
end
