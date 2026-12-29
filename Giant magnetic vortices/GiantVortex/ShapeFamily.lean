module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import GiantVortex.Frozen.RadialMinimizerExistenceV1

public section
open Set
namespace GiantVortex.Shape

/-- A family-dependent bound which holds for every family holds beyond
a common degree. At each pair of indices choose a counterexample whenever
possible. Proposition 2.1 fills precisely the other entries. -/
theorem uniform_of_all_families
    (J : Set (Ioo (0 : ℝ) 4)) (N : ℕ) (hN : 2 ≤ N)
    (P : J → ℕ → ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → Prop)
    (h : ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
      ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
      ∀ hm : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
        radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
      ∃ M : ℕ, ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) →
        P β n (U β n) (radialMagneticRadius (hN.trans n.property)
          β.1.property.1 (hU β n) (hm β n))) :
    ∃ M : ℕ, ∃ hM : 2 ≤ M, ∀ β : J, ∀ n : ℕ, ∀ hn : M ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n (β.1 : ℝ) U,
      ∀ hm : (∀ V, RadialAdmissible n (β.1 : ℝ) V →
        radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
      P β n U (radialMagneticRadius (hM.trans hn) β.1.property.1 hU hm) := by
  classical
  let X (β : J) (n : Ici N) := { U : (ℝ → ℝ) × (ℝ → ℝ) //
    RadialAdmissible n.val (β.1 : ℝ) U ∧ ∀ V, RadialAdmissible n.val (β.1 : ℝ) V →
      radialEnergy n.val (β.1 : ℝ) U ≤ radialEnergy n.val (β.1 : ℝ) V }
  let Q (β : J) (n : Ici N) (u : X β n) :=
    P β n u.val (radialMagneticRadius (hN.trans n.property) β.1.property.1
      u.property.1 u.property.2)
  have pick : ∀ β n, ∃ u : X β n, Q β n u → ∀ v, Q β n v := by
    intro β n
    by_cases hbad : ∃ v, ¬ Q β n v
    · obtain ⟨v, hv⟩ := hbad
      exact ⟨v, fun hh => (hv hh).elim⟩
    obtain ⟨u, hu⟩ := (radial_minimizer_exists n
      (le_trans (by decide : 1 ≤ 2) (hN.trans n.property)) _ β.1.property.1).1
    exact ⟨⟨u, hu⟩, fun _ v => Classical.byContradiction fun hv => hbad ⟨v, hv⟩⟩
  choose u hu using pick
  obtain ⟨M, hM⟩ := h (fun β n => (u β n).val)
    (fun β n => (u β n).property.1) (fun β n => (u β n).property.2)
  refine ⟨max N M, hN.trans (le_max_left _ _), ?_⟩
  intro β n hn U hU hm
  let m : Ici N := ⟨n, (le_max_left _ _).trans hn⟩
  exact hu β m (hM β m ((le_max_right _ _).trans hn)) ⟨U, hU, hm⟩

end GiantVortex.Shape
end
