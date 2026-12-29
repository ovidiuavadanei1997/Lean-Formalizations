module

public import GiantVortex.ExteriorBesselRestriction
public import GiantVortex.ExteriorBesselTerminalRelation
public import GiantVortex.ExteriorBesselUniqueness
public import GiantVortex.ExteriorBesselGreenNonlinear
import Mathlib.Tactic.Linarith

/-! Farther-tail comparison in a ball chosen to contain arbitrary competitors. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Every finite radius admits a later ray on which all same-amplitude Volterra
solutions in that ball coincide. The cutoff may depend on the competitors' size. -/
theorem exists_later_volterra_unique_ball (ρ : ℝ) (hρ : 0 < ρ)
    (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hR : 1 ≤ (R : ℝ)) (hmR : 1 ≤ Real.sqrt 2 * (R : ℝ))
    (hμR : 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ))
    (n : ℕ) (hn : 0 < n) (r : ℝ) :
    ∃ Z : Ioi (0 : ℝ), (Y : ℝ) ≤ (Z : ℝ) ∧
      ∀ A B : ℝ, ∀ z v : ExteriorC2Space β Z,
        ‖z‖ ≤ r → ‖v‖ ≤ r →
        ExteriorVolterraRelation n hn R A B z z →
        ExteriorVolterraRelation n hn R A B v v → z = v := by
  obtain ⟨C, _, hdiff⟩ := exists_uniform_volterra_difference_bound ρ hρ
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have hlimit : Tendsto (fun t : ℝ => C * (34 * r + 21 * r ^ 2) *
      Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (C * (34 * r + 21 * r ^ 2))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlimit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let Z : Ioi (0 : ℝ) := ⟨max (Y : ℝ) K, Y.property.trans_le (le_max_left _ _)⟩
  refine ⟨Z, le_max_left _ _, ?_⟩
  intro A B z v hz hv hzz hvv
  have hbound := hdiff β R Z hgap hR hmR hμR n hn r A B z v z v
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hv) hzz hvv
  have hsmall : C * (34 * r + 21 * r ^ 2) * Real.exp (-(3 * ρ) * (Z : ℝ)) < 1 :=
    hK Z (le_max_right _ _)
  have hnormeq : ‖z - v‖ = 0 := by
    apply le_antisymm ?_ (norm_nonneg _)
    by_contra hneg
    have hpos : 0 < ‖z - v‖ := lt_of_not_ge hneg
    have hlt : C * (34 * r + 21 * r ^ 2) * Real.exp (-(3 * ρ) * (Z : ℝ)) * ‖z - v‖ < ‖z - v‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hpos
    exact (not_lt_of_ge hbound) hlt
  exact sub_eq_zero.mp (norm_eq_zero.mp hnormeq)

/-- Restrict both competitors to a later ray with contraction constant below
one, then continue their identical Cauchy data backwards to the original cutoff. -/
theorem exterior_bessel_unrestricted_unique {ρ : ℝ} (hρ : 0 < ρ)
    (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hR : 1 ≤ (R : ℝ)) (hmR : 1 ≤ Real.sqrt 2 * (R : ℝ))
    (hμR : 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ))
    (n : ℕ) (hn : 0 < n) (A B : ℝ) (z v : ExteriorC2Space β Y)
    (hz : ExteriorEquations R z) (hcz : ExteriorBesselCoefficients n hn R A B z)
    (hv : ExteriorEquations R v) (hcv : ExteriorBesselCoefficients n hn R A B v) :
    z = v := by
  obtain ⟨Z, hYZ, huniq⟩ := exists_later_volterra_unique_ball ρ hρ β R Y hgap hR hmR hμR
    n hn (max ‖z‖ ‖v‖)
  obtain ⟨z', hz', hzn, hzeq, hzc⟩ := exists_exterior_restriction hYZ z
  obtain ⟨v', hv', hvn, hveq, hvc⟩ := exists_exterior_restriction hYZ v
  have he : z' = v' := huniq A B z' v' (hzn.trans (le_max_left _ _)) (hvn.trans (le_max_right _ _))
    (exteriorEquations_volterraRelation hρ β R Z hgap hR hmR hμR n hn A B z'
      (hzeq R hz) (hzc n hn R A B hcz))
    (exteriorEquations_volterraRelation hρ β R Z hgap hR hmR hμR n hn A B v'
      (hveq R hv) (hvc n hn R A B hcv))
  apply exteriorEquations_eq_of_tail_eq R z v hz hv ⟨Z, hYZ⟩
  intro j x hx
  have h1 := hz' j.castSucc ⟨x, hx⟩
  have h2 := hv' j.castSucc ⟨x, hx⟩
  rw [he] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

end GiantVortex
end
