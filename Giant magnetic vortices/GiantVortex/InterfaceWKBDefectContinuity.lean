module

public import GiantVortex.InterfaceWKBSymbolContinuity

/-! Joint continuity of the actual limiting WKB defect on the physical ray. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem limiting_defect_joint_continuous (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) {L : ℝ} (hL : 2 ≤ L) :
    let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    Continuous (fun z : J × Ici L => (z.1 : ℝ) * (interfaceOrbit z.1).1 (-(z.2 : ℝ)) ^ 2 -
      (3 / 4 : ℝ) * (derivWithin (p z.1) (Ici L) z.2) ^ 2 / (p z.1 z.2) ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin (p z.1) (Ici L)) (Ici L) z.2 / p z.1 z.2) := by
  exact
    let hp := limiting_symbols_joint_continuous J hJ hL
    let hΦ := (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg)
    let hβ : Continuous (fun z : J × Ici L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    let hp₀ (z : J × Ici L) := ((limiting_momentum_properties z.1 hL).2 z.2 z.2.property).1.ne'
    ((hβ.mul (hΦ.pow 2)).sub
      ((continuous_const.mul (hp.2.1.pow 2)).div (hp.1.pow 2) (fun z => pow_ne_zero 2 (hp₀ z)))).add
      ((continuous_const.mul hp.2.2).div hp.1 hp₀)

end GiantVortex.InterfaceWKB
end
