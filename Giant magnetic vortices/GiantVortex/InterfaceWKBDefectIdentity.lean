module

public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.TerminalWKBAmplitude
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

/-! Exact identification with the limiting defect printed in Lemma 6.4. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem limiting_defect_eq_amplitude_curvature (β : Ioo (0 : ℝ) 4)
    {L η : ℝ} (hL : 2 ≤ L) (hη : η ∈ Ici L) :
    let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η =
      (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 - sqrt (p η) *
        derivWithin (derivWithin (fun t => (sqrt (p t))⁻¹) (Ici L)) (Ici L) η := by
  exact
    let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    let hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    let hp : Continuous p :=
      (((hU.2.1.continuous.comp continuous_neg).pow 2).sub continuous_const).sqrt
    let hd := limiting_momentum_properties β hL
    calc
      _ = (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
          ((3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 -
            (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η) := by ring
      _ = _ := congrArg (fun z : ℝ => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 - z)
        (TerminalWKB.sqrt_mul_second_derivWithin_inv_sqrt (uniqueDiffOn_Ici L) hp hd.1
          (fun t ht => (hd.2 t ht).1) hη).symm

end GiantVortex.InterfaceWKB
end
