module

public import GiantVortex.InterfaceWKBMagneticJetContinuity
public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.InterfaceWKBSymbolFormulas

/-! Joint parameter-space continuity of the actual limiting momentum and both jets. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem limiting_symbols_joint_continuous (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) {L : ℝ} (hL : 2 ≤ L) :
    let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    Continuous (fun z : J × Ici L => p z.1 z.2) ∧
      Continuous (fun z : J × Ici L => derivWithin (p z.1) (Ici L) z.2) ∧
      Continuous (fun z : J × Ici L => derivWithin (derivWithin (p z.1) (Ici L)) (Ici L) z.2) := by
  exact
    let Γ : J → ℝ → ℝ := fun β t => (interfaceOrbit β).2 (-t)
    let p : J → ℝ → ℝ := fun β t => sqrt (Γ β t ^ 2 - (β : ℝ))
    let hΓ := inward_magnetic_jets_joint_continuous J hJ L
    let hβ : Continuous (fun z : J × Ici L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    let hp : Continuous (fun z : J × Ici L => p z.1 z.2) := ((hΓ.1.pow 2).sub hβ).sqrt
    let hp₀ : ∀ z : J × Ici L, p z.1 z.2 ≠ 0 := fun z =>
      ((limiting_momentum_properties z.1 hL).2 z.2 z.2.property).1.ne'
    let hU (β : J) : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    let hf (β : J) (η : ℝ) (hη : η ∈ Ici L) := symbol_derivative_formulas
      (uniqueDiffOn_Ici L) (limiting_momentum_properties β hL).1
      ((hU β).2.1.comp contDiff_id.neg).contDiffOn
      (fun t ht => sq_sqrt (momentum_bounds (β : Ioo (0 : ℝ) 4).property.1 (hL.trans ht)
        (inward_gamma_linear_lower β t)).1.le) hη
      ((limiting_momentum_properties β hL).2 η hη).1.ne'
    let hp₁ : Continuous (fun z : J × Ici L => derivWithin (p z.1) (Ici L) z.2) :=
      ((hΓ.1.mul hΓ.2.1).div hp hp₀).congr (fun z => (hf z.1 z.2 z.2.property).1.symm)
    ⟨hp, hp₁,
      (((hΓ.2.1.pow 2).add (hΓ.1.mul hΓ.2.2)).sub (hp₁.pow 2)).div hp hp₀ |>.congr
        (fun z => (hf z.1 z.2 z.2.property).2.symm)⟩

end GiantVortex.InterfaceWKB
end
