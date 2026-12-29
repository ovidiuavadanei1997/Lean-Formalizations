module

public import GiantVortex.RightTailEquation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import GiantVortex.RightTailResponsePair
import GiantVortex.RightTailSources
import GiantVortex.RightTailModes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two Volterra maps are jointly smooth in the two amplitudes and
the unknown tail. The nonlinear estimate is uniform over all cutoffs. -/

public section
open Set
namespace GiantVortex.RightTail

theorem exists_uniform_maps (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (r : Option ℝ),
      1 ≤ (K : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      large r (Real.sqrt 2) → large r (Real.sqrt (2 * (β : ℝ))) →
      ∀ a : ℝ × ℝ, ∃ P : (ℝ × ℝ) × ExteriorC2Space β K → ExteriorC2Space β K,
        ContDiff ℝ 2 P ∧ (∀ z u, volterra r (a + z) u (P (z,u))) ∧
        (∀ z, ‖P (z,0)‖ ≤ C * (|(a + z).1| + |(a + z).2|)) ∧
        ∀ z b, 0 ≤ b → ∀ u v, ‖u‖ ≤ b → ‖v‖ ≤ b →
          ‖P (z,u) - P (z,v)‖ ≤
            C * (34 * b + 21 * b ^ 2) * Real.exp (-(3 * ρ) * (K : ℝ)) * ‖u - v‖ := by
  obtain ⟨A, hA, hl⟩ := exists_modes ρ hρ
  obtain ⟨B, hB, hv⟩ := exists_response ρ hρ
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro β K r hK hg hm hμ a
  obtain ⟨L, hL⟩ := hl β K r hK hg hm hμ
  obtain ⟨V, hV⟩ := hv β K r hK hg hm hμ
  obtain ⟨S, hS, hzero, hs, hd⟩ := exists_sources β K hρ hg
  have hVC : ContDiff ℝ 2 V := by fun_prop
  refine ⟨fun p => L (a + p.1) + V (S p.2), ?_, ?_, ?_, ?_⟩
  · exact (L.contDiff.comp (contDiff_const.add contDiff_fst)).add
      (hVC.comp (hS.comp contDiff_snd))
  · intro z u
    apply volterra_of_rows (hL (a+z)).2
    intro x
    refine ⟨row_of_scaled ((hV (S u)).1 x).1 ?_, row_of_scaled ((hV (S u)).1 x).2 ?_⟩
    · intro t
      simpa only [source, HalfLineC1.extend_coe] using (hs u t).1
    · intro t
      simpa only [source, HalfLineC1.extend_coe] using (hs u t).2
  · intro z
    change ‖L (a+z) + V (S 0)‖ ≤ _
    rw [hzero, map_zero, add_zero]
    exact (hL (a+z)).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro z b hb u v hu hv'
    rw [add_sub_add_left_eq_sub, ← map_sub]
    have he : Real.exp (-ρ * (K : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) K.property.le)
    have hB' := (mul_le_of_le_one_right hB.le he).trans (le_max_right A B)
    exact (hV (S u - S v)).2.trans ((mul_le_mul hB' (hd b hb u v hu hv')
      (norm_nonneg _) (hA.le.trans (le_max_left _ _))).trans_eq (by ring))

end GiantVortex.RightTail
end
