module

public import GiantVortex.ExteriorEntryRates
public import GiantVortex.ExteriorRadialJetBounds
public import GiantVortex.RadialUniformNearVacuumEntry
public import GiantVortex.TranslatedExponentialJetBounds
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Assembly of the manuscript's exterior entry, barriers and radial derivative estimates. -/

public section
open Set
namespace GiantVortex

theorem exterior_entry_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (_hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      0 < Real.sqrt 2 - ρ ∧ 0 < Real.sqrt (2 * (β : ℝ)) - ρ ∧
        Real.sqrt (2 * (β : ℝ)) - ρ < 2 * (Real.sqrt 2 - ρ)) ∧
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H : ℝ → ℝ := fun y => 1 - U.1 (R + y)
            let S : ℕ → Set ℝ := fun j =>
              (fun y : ℝ =>
                Real.exp ((Real.sqrt 2 - ρ) * (y - K)) * |iteratedDeriv j Γ y| +
                Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * (y - K)) *
                  |iteratedDeriv j H y|) '' Ici K
            (∀ j : ℕ, j ≤ 2 → BddAbove (S j)) ∧
              (∑ j ∈ Finset.range 3, sSup (S j)) ≤ C :=
by
  have hd : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  let ε := min (1 / 4 : ℝ) (ρ ^ 2 / 100)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hd (by norm_num))
  let A : ℝ := 1 + 1 / ρ ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  constructor
  · intro β hβ
    exact (RadialExterior.exterior_entry_rate_gap J hρ hgap β hβ).2.2
  · obtain ⟨K₀, hK₀, hentry⟩ := RadialExterior.exists_uniform_near_vacuum_entry J hJ ε hε
    refine ⟨K₀, hK₀, 3 * (16 + 28 * A), by positivity, ?_⟩
    intro K hK
    obtain ⟨N, hN, hentryN⟩ := hentry K hK
    refine ⟨N, hN, ?_⟩
    intro β hβ n hn U hU hmin R Γ H S
    obtain ⟨ha, hpentry, hgentry⟩ := hentryN β hβ n hn U hU hmin
    change 1 ≤ R + K at ha
    change 1 - ε ≤ U.1 (R + K) at hpentry
    change (n : ℝ) / (R + K) * U.2 (R + K) ≤ 1 at hgentry
    have ha0 : 0 < R + K := lt_of_lt_of_le (by norm_num) ha
    have hn1 : 1 ≤ n := (by norm_num : 1 ≤ 2).trans (hN.trans hn)
    obtain ⟨hm, hμ, hrateG, hrateH, hrates⟩ :=
      RadialExterior.exterior_entry_rate_gap J hρ hgap β hβ
    have hmargin := fun t => RadialExterior.exterior_entry_margins β (t := t) hρ hm hμ
    have hG := RadialExterior.magnetic_sharp_bound_of_entry hn1 β.property.1 hU hmin
      ha0 hd hrateG hpentry hgentry (fun t ht => (hmargin t ht).1)
    have hH := RadialExterior.scalar_sharp_bound_of_entry hn1 β.property.1 hU hmin
      ha0 hd hrateH hrates.le hpentry (fun t ht => (hmargin t ht).2)
      (fun u hu => (hG u hu).2)
    have hjets := RadialExterior.exterior_radial_jet_bounds hn1 β.property.1 β.property.2.le
      hU hmin ha hrateG.le hrateH.le hrates.le hA.le hG hH
    obtain ⟨hGreg, hHreg, _heq⟩ := RadialExterior.exterior_classical_equations hn1 hU hmin
    have hGweight := translated_exponential_jet_bound ha0 hrateG.le
      (by norm_num : (0 : ℝ) ≤ 13) hGreg hjets.1 K le_rfl
    have hHweight := translated_exponential_jet_bound ha0 hrateH.le
      (show 0 ≤ 28 * A + 3 by positivity) hHreg hjets.2 K le_rfl
    have hpoint : ∀ j : ℕ, j ≤ 2 → ∀ x ∈ S j, x ≤ 16 + 28 * A := by
      intro j hj x hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hg := hGweight y hy j hj
      have hh := hHweight y hy j hj
      change Real.exp ((Real.sqrt 2 - ρ) * (y - K)) * |iteratedDeriv j Γ y| ≤ 13 at hg
      change Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * (y - K)) *
        |iteratedDeriv j H y| ≤ 28 * A + 3 at hh
      linarith only [hg, hh]
    refine ⟨fun j hj => ⟨16 + 28 * A, hpoint j hj⟩, ?_⟩
    have hsup : ∀ j : ℕ, j ≤ 2 → sSup (S j) ≤ 16 + 28 * A := by
      intro j hj
      exact csSup_le ⟨_, ⟨K, le_rfl, rfl⟩⟩ (hpoint j hj)
    calc
      (∑ j ∈ Finset.range 3, sSup (S j)) ≤ ∑ _j ∈ Finset.range 3, (16 + 28 * A) :=
        Finset.sum_le_sum (fun j hj => hsup j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = 3 * (16 + 28 * A) := by simp; ring

end GiantVortex
end
