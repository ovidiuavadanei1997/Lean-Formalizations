module

import GiantVortex.Internal.RightTailManifoldProviderV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import GiantVortex.Frozen.InterfaceOrbitV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.ExteriorCoefficientLimits
public import GiantVortex.RightTailEquation
public import GiantVortex.RightTailTraceRegularity
public import Mathlib.Topology.Order.Compact

public section
open Set Filter GiantVortex.PairedHalfLineC2 GiantVortex.RightTail
open scoped Topology
namespace GiantVortex

/-- Lemma 8.5. Both families on the unit amplitude disk. Their images are
graphs in the physical trace coordinates. The degree thresholds are uniform
on relatively compact coupling sets at each fixed cutoff. -/
theorem right_tail_manifold :
∀ J : Set (Ioo (0 : ℝ) 4), IsCompact (closure J) →
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ b : ℝ, 0 < b ∧
  ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N, ∃ L : Ioi (0 : ℝ) → ℕ,
  ∀ β ∈ J, ∃ G H : ℝ, 0 < G ∧ 0 < H ∧
    Tendsto (fun y => (interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1:ℝ)) ∧
    Tendsto (fun y => (1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2*(β:ℝ)) * y)))
      atTop (𝓝 (1:ℝ)) ∧
    let B : Set (ℝ × ℝ) := {z | z.1^2 + z.2^2 < 1}
    let E := ExteriorC2Space β K
    let θ := fun (T : ℝ × ℝ → E) z => cauchyTrace (T z)
    let family := fun (r : Option ℝ) (T : ℝ × ℝ → E) =>
      ContDiffOn ℝ 2 T B ∧ ContDiffOn ℝ 2 (θ T) B ∧
      (∀ z ∈ B, ‖T z‖ ≤ b ∧ volterra r ((G,H)+z) (T z) (T z) ∧
        ∀ v, ‖v‖ ≤ b → volterra r ((G,H)+z) v v → v = T z) ∧
      (∀ z ∈ B, ∀ w ∈ B,
        Real.sqrt ((z.1-w.1)^2 + (z.2-w.2)^2) ≤
          D * Real.sqrt (∑ i, (θ T z i - θ T w i)^2)) ∧
      (∃ V : Set (ℝ × ℝ), IsOpen V ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 2 g V ∧
        θ T '' B = {x : Fin 4 → ℝ | (x 1,-x 0) ∈ V ∧ (x 2,x 3) = g (x 1,-x 0)}) ∧
      θ T '' B = {x | ∃ z ∈ B, ∃ v : E, ‖v‖ ≤ b ∧ volterra r ((G,H)+z) v v ∧
        Tendsto (fun y => fieldG v 0 y) atTop (𝓝 0) ∧
        Tendsto (fun y => fieldH v 0 y) atTop (𝓝 0) ∧ x = cauchyTrace v}
    ∃ T : ℝ × ℝ → E, family none T ∧
      (∀ y : Ici (K:ℝ), fieldG (T 0) 0 y = (interfaceOrbit β).2 y ∧
        fieldH (T 0) 0 y = 1 - (interfaceOrbit β).1 y) ∧
      θ T 0 = ![(interfaceOrbit β).1 K, (interfaceOrbit β).2 K,
        deriv (interfaceOrbit β).1 K, deriv (interfaceOrbit β).2 K] ∧
      Set.range (fderiv ℝ (θ T) 0) = interfaceRightData β K ∧
      ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let hnpos := (by decide : 0 < 2).trans_le (hN.trans hn)
        let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
          ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
        let Φ := fun y : ℝ => U.1 ((R:ℝ)+y)
        let Γ := fun y : ℝ => (n:ℝ) / ((R:ℝ)+y) * U.2 ((R:ℝ)+y)
        ∃ F : ℝ × ℝ → E, family (some R) F ∧
          (let f := fun z => θ F z - θ T z
           let x : ℝ × ℝ := (1,0)
           let y : ℝ × ℝ := (0,1)
           let d := fun (z h : ℝ × ℝ) => fderiv ℝ f z h
           let dd := fun (z h k : ℝ × ℝ) => fderiv ℝ (fun t => d t h) z k
           ∀ z ∈ B, ‖f z‖ + ‖d z x‖ + ‖d z y‖ + ‖dd z x x‖ + ‖dd z x y‖ + ‖dd z y y‖
             ≤ C / (R:ℝ)) ∧
          ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
            (∀ ε : Ioi (0 : ℝ), L ε ≤ n → |a-G| + |c-H| < (ε:ℝ)) ∧
            let z := (a-G,c-H)
            z ∈ B ∧ ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
              (exteriorScalarCoefficient β R c) (F z) ∧
            (∀ y : Ici (K:ℝ), fieldG (F z) 0 y = Γ y ∧ fieldH (F z) 0 y = 1 - Φ y) ∧
            ![Φ K, Γ K, deriv Φ K, deriv Γ K] = θ F z :=

by exact GiantVortex.Internal.right_tail_manifold_v1

end GiantVortex
end

