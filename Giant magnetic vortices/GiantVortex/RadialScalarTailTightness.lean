module

public import GiantVortex.RadialMiddleScalarIntegral
public import GiantVortex.RadialMovingScalarTail
import Mathlib.Tactic.Linarith

/-! Uniform radial graph-tail smallness by splitting at a sublinear moving cutoff. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem exists_uniform_scalar_tail_integral_small (b : ℝ) (hb : 0 < b)
    (M₀ ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ M₀ ≤ M ∧ ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        let F : ℝ → ℝ := fun η => (1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        MemLp F 2 (volume.restrict (Ioi M)) ∧
          MemLp F₂ 2 (volume.restrict (Ioi M)) ∧
          (∫ η in Ioi M, F η ^ 2 + F₂ η ^ 2) < ε := by
  obtain ⟨L, hL, c, hc, D, _, N₀, _, hmiddle⟩ :=
    exists_uniform_middle_scalar_integral_bound b hb
  have hlim : Tendsto (fun M : ℝ => D * Real.exp (-c * M ^ 2)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one, Real.rpow_one] using
      tendsto_pow_mul_moving_gaussian D 0 hc zero_lt_one
  obtain ⟨M, hM, hsmall⟩ := ((eventually_ge_atTop (max L M₀)).and
    (hlim.eventually_lt_const (half_pos hε))).exists
  obtain ⟨N₁, hN₁, hfar⟩ := exists_uniform_moving_scalar_tail_small b hb
    (α := 1 / 4) (by norm_num) (by norm_num) (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (RadialCore.eventually_quarter_core_window (1 / 4) M 0 (by norm_num) (by norm_num))
  obtain ⟨N₂, _, hlarge⟩ := RadialCore.exists_uniform_radius_ge b hb (max T 0) (le_max_right _ _)
  refine ⟨M, hL.trans ((le_max_left L M₀).trans hM), (le_max_right L M₀).trans hM,
    max N₁ (max N₀ N₂), hN₁.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβ4 U hU hmin R F F₂
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin R).mpr rfl
  have hwindow := hT R ((le_max_left T 0).trans
    (hlarge n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2))
  have hm := hmiddle n (by omega) β hβb hβ4 U hU hmin M (R ^ (1 / 4 : ℝ))
    ((le_max_left L M₀).trans hM) hwindow.2.2.1
  have ht := hfar n (by omega) β hβb hβ4 U hU hmin
  have hmem := scalar_tail_memLp_of_minimum (show 2 ≤ n by omega) (hb.trans_le hβb)
    hU hmin (zero_le_one.trans (hL.trans ((le_max_left L M₀).trans hM)))
  have hiM : IntegrableOn (fun η => F η ^ 2 + F₂ η ^ 2) (Ioc M (R ^ (1 / 4 : ℝ))) := by
    simpa only [IntegrableOn, Pi.add_def] using hm.1.integrable_sq.add hm.2.1.integrable_sq
  have hiT : IntegrableOn (fun η => F η ^ 2 + F₂ η ^ 2) (Ioi (R ^ (1 / 4 : ℝ))) := by
    simpa only [IntegrableOn, Pi.add_def] using ht.2.1.integrable_sq.add ht.2.2.1.integrable_sq
  have hsplit : (∫ η in Ioi M, F η ^ 2 + F₂ η ^ 2) =
      (∫ η in Ioc M (R ^ (1 / 4 : ℝ)), F η ^ 2 + F₂ η ^ 2) +
      (∫ η in Ioi (R ^ (1 / 4 : ℝ)), F η ^ 2 + F₂ η ^ 2) := by
    simpa only [Ioc_union_Ioi_eq_Ioi hwindow.2.2.2] using
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hiM hiT
  exact ⟨hmem.1, hmem.2, hsplit.trans_lt
    ((add_lt_add (hm.2.2.trans_lt hsmall) ht.2.2.2).trans_eq (add_halves ε))⟩

end GiantVortex.RadialOrigin
end
