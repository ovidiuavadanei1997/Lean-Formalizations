module

public import GiantVortex.InterfaceWKBReflectionJets
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Joint parameter-space continuity of both actual inward magnetic jets. -/

public section
open Set
namespace GiantVortex.InterfaceWKB

theorem inward_magnetic_jets_joint_continuous (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) (L : ℝ) :
    let Γ : J → ℝ → ℝ := fun β t => (interfaceOrbit β).2 (-t)
    Continuous (fun z : J × Ici L => Γ z.1 z.2) ∧
      Continuous (fun z : J × Ici L => derivWithin (Γ z.1) (Ici L) z.2) ∧
      Continuous (fun z : J × Ici L => derivWithin (derivWithin (Γ z.1) (Ici L)) (Ici L) z.2) := by
  exact
    let hm : Continuous (fun z : J × Ici L => (z.1, -(z.2 : ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg
    let hΓ := (LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJ).comp hm
    let hΦ := (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ).comp hm
    let hΓ₁ := ((LeftlineInterfaceBackgroundJointContinuityV1.gauge_velocity_joint_continuous J hJ).comp hm).neg
    let hU (β : J) : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    ⟨hΓ, hΓ₁.congr (fun z =>
        (reflected_first_jet (hU z.1).2.1 (uniqueDiffOn_Ici L z.2 z.2.property)).symm),
      ((continuous_const.mul hΓ).mul (hΦ.pow 2)).congr (fun z =>
        ((reflected_second_jet (hU z.1).2.1 (uniqueDiffOn_Ici L) z.2.property).trans
          ((hU z.1).2.2.2.1 (-(z.2 : ℝ)))).symm)⟩

end GiantVortex.InterfaceWKB
end
