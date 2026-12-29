module

public import GiantVortex.RadialFiniteWeberMovingData

/-! Uniform transfer of eventual radius properties to full radial minimizers. -/

public section
open Set Filter
namespace GiantVortex.RadialFiniteWeber

/-- Every eventual property of a large radius holds uniformly for actual
minimizers over a compact coupling set once the degree is sufficiently large. -/
theorem canonical_radius_eventually (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {P : ℝ → Prop} (hP : ∀ᶠ R in atTop, P R) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      P (radialMagneticRadius (hN.trans hn) β.property.1 hU hmin) := by
  obtain ⟨βlo, hβlo, _, hβloJ⟩ := moving_data_coupling_lower J hJ
  obtain ⟨S, hS⟩ := eventually_atTop.mp hP
  obtain ⟨N, hN, hrad⟩ := RadialCore.exists_uniform_radius_ge βlo hβlo (max 0 S) (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  have hchar := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).2 rfl
  exact hS R ((le_max_right _ _).trans
    (hrad n hn (β : ℝ) (hβloJ β hβ) β.property.2.le U hU hmin R hchar.1 hchar.2))

end GiantVortex.RadialFiniteWeber
end
