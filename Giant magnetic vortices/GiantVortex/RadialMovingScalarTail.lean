module

public import GiantVortex.MovingCoreScalarIntegral
public import GiantVortex.ReflectedScalarGraphIntegral
public import GiantVortex.L2PairIntegral

/-! The actual zero-extended radial scalar has a uniformly vanishing moving far tail. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialOrigin

theorem exists_uniform_moving_scalar_tail_small (b : ℝ) (hb : 0 < b)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        1 ≤ R - R ^ α ∧
          MemLp (fun η => (1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)) 2
            (volume.restrict (Ioi (R ^ α))) ∧
          MemLp (fun η => if η < R then deriv (deriv U.1) (R - η) else 0) 2
            (volume.restrict (Ioi (R ^ α))) ∧
          (∫ η in Ioi (R ^ α),
            ((1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)) ^ 2 +
              (if η < R then deriv (deriv U.1) (R - η) else 0) ^ 2) < ε := by
  obtain ⟨N, hN, hphysical⟩ := exists_uniform_moving_core_integral_small b hb hα hα1 ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R
  have hI := hphysical n hn β hβb hβ4 U hU hmin
  have href := IntervalCalculus.scalar_graph_reflection U.1 (deriv (deriv U.1)) R (R ^ α)
    hI.2.1 hI.2.2.1
  exact ⟨hI.1,
    href.1.mono_measure (Measure.restrict_mono_set volume Ioi_subset_Ici_self),
    href.2.1.mono_measure (Measure.restrict_mono_set volume Ioi_subset_Ici_self),
    (integral_Ici_eq_integral_Ioi.symm.trans href.2.2).trans_lt hI.2.2.2⟩

theorem exists_uniform_moving_scalar_tail_norm_small (b : ℝ) (hb : 0 < b)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        let F : ℝ → ℝ := fun η => (1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        1 ≤ R - R ^ α ∧
          MemLp F 2 (volume.restrict (Ioi (R ^ α))) ∧
          MemLp F₂ 2 (volume.restrict (Ioi (R ^ α))) ∧
          (eLpNorm F 2 (volume.restrict (Ioi (R ^ α)))).toReal +
            (eLpNorm F₂ 2 (volume.restrict (Ioi (R ^ α)))).toReal < ε := by
  obtain ⟨N, hN, htail⟩ := exists_uniform_moving_scalar_tail_small b hb hα hα1 (ε ^ 2 / 2)
    (div_pos (sq_pos_of_pos hε) (by norm_num))
  refine ⟨N, hN, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R F F₂
  have hI := htail n hn β hβb hβ4 U hU hmin
  exact ⟨hI.1, hI.2.1, hI.2.2.1,
    IntervalCalculus.eLpNorm_pair_lt_of_integral_sq_lt hI.2.1 hI.2.2.1 hε hI.2.2.2⟩

end GiantVortex.RadialOrigin
end
