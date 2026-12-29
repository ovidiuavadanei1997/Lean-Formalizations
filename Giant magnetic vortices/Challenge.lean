module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

/-! # Giant magnetic vortex strings
The last two theorems are the main results. The first four ensure attainment and
give the objects used to state them. Only the six theorem proofs are omitted. -/
noncomputable section
public section
open Set Filter MeasureTheory Asymptotics
open scoped ENNReal ContDiff Topology
namespace GiantVortex

-- In the library these definitions live in separate modules. At each boundary
-- clear Lean's transient cache of generated proof names, so equal auxiliary
-- proofs receive the same names as in the original modules.

/-- Nonnegative radial profiles on the positive ray with local H¹ regularity,
continuous representatives, the four boundary limits and finite energy in each term. -/
@[expose] def RadialAdmissible (n : ℕ) (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContinuousOn U.1 (Ioi 0) ∧ ContinuousOn U.2 (Ioi 0) ∧
  (∀ A B : ℝ, 0 < A → A ≤ B →
    AbsolutelyContinuousOnInterval U.1 A B ∧ AbsolutelyContinuousOnInterval U.2 A B ∧
    MemLp U.1 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv U.1) 2 (volume.restrict (Icc A B)) ∧
    MemLp U.2 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv U.2) 2 (volume.restrict (Icc A B))) ∧
  (∀ r : ℝ, 0 < r → 0 ≤ U.1 r ∧ 0 ≤ U.2 r) ∧
  Tendsto U.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  Tendsto U.2 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
  Tendsto U.1 atTop (𝓝 1) ∧ Tendsto U.2 atTop (𝓝 0) ∧
  IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => r * (deriv U.1 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => β / 2 * r * (1 - (U.1 r) ^ 2) ^ 2) (Ioi 0)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Dimensionless radial string tension integrated over the positive ray. -/
@[expose] def radialEnergy (n : ℕ) (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2 + r * (deriv U.1 r) ^ 2 +
    (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2 +
    β / 2 * r * (1 - (U.1 r) ^ 2) ^ 2

/-- Proposition 2.1. Attainment, radial equations, strict signs and both endpoint estimates. -/
theorem radial_minimizer_exists :
    ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 < β →
    (∃ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U ∧
      ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) ∧
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
    (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
    ContDiffOn ℝ ∞ U.1 (Ioi 0) ∧ ContDiffOn ℝ ∞ U.2 (Ioi 0) ∧
    (∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv U.1) r + r⁻¹ * deriv U.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 * U.1 r + β * U.1 r * (U.1 r ^ 2 - 1) ∧
      deriv (deriv U.2) r - r⁻¹ * deriv U.2 r = 2 * U.2 r * U.1 r ^ 2) ∧
    (∀ r ∈ Ioi (0 : ℝ), 0 < U.1 r ∧ U.1 r < 1 ∧ 0 < U.2 r ∧ U.2 r < 1 ∧
      0 < deriv U.1 r ∧ deriv U.2 r < 0) ∧
    (∃! c : ℝ, 0 < c ∧
      (fun r => U.1 r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) ∧
    (∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ Ici (1 : ℝ),
      ∑ j ∈ Finset.range 3, (|iteratedDeriv j U.2 u| +
        |iteratedDeriv j (fun s => 1 - U.1 s) u|) ≤ C * Real.exp (-c * u)) := by sorry

/-- The magnetic profile determines a unique positive radius through its quadratic term. -/
theorem radialMagneticRadius_existsUnique {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by sorry

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Magnetic radius selected by that expansion, for degrees at least two. -/
@[expose] noncomputable def radialMagneticRadius {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) : ℝ :=
  Classical.choose (radialMagneticRadius_existsUnique hn hβ hU hmin)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
section
-- Use the normed-field instance from the interface equation module.
attribute [local instance 1100] NormedField.toNormedSpace
/-- The planar interface equations with affine normalization at the normal end
and the superconducting limits at the other end. -/
@[expose] def InterfaceSolution (β : Set.Ioo (0 : ℝ) 4) (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ 2 U.1 ∧
  ContDiff ℝ 2 U.2 ∧
  (∀ y : ℝ,
    deriv (deriv U.1) y = U.2 y ^ 2 * U.1 y + (β : ℝ) * U.1 y * (U.1 y ^ 2 - 1)) ∧
  (∀ y : ℝ, deriv (deriv U.2) y = 2 * U.2 y * U.1 y ^ 2) ∧
  Tendsto U.1 atBot (𝓝 0) ∧
  Tendsto (fun y : ℝ => U.2 y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) ∧
  Tendsto U.1 atTop (𝓝 1) ∧
  Tendsto U.2 atTop (𝓝 0)
end

/-- Theorem 3.3. Unique normalized interface, signs, monotonicity and first integral. -/
theorem interface_exists_unique (β : ℝ) (hβ₀ : 0 < β) (hβ₄ : β < 4) :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution ⟨β, hβ₀, hβ₄⟩ U ∧
      (∀ V : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution ⟨β, hβ₀, hβ₄⟩ V → V = U) ∧
      (∀ y : ℝ,
        0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
        0 < U.2 y ∧ -Real.sqrt β < deriv U.2 y ∧ deriv U.2 y < 0 ∧
        0 < deriv (deriv U.2) y) ∧
      (∀ y : ℝ,
        (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
          U.2 y ^ 2 * U.1 y ^ 2 + (β / 2) * (1 - U.1 y ^ 2) ^ 2) := by sorry

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The canonical pair of planar profiles, selected by uniqueness. -/
@[expose] noncomputable def interfaceOrbit (β : Set.Ioo (0 : ℝ) 4) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  Classical.choose
    (show ∃! U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β U from by
      obtain ⟨U, hU, hunique, _hsigns, _hH⟩ :=
        interface_exists_unique (β : ℝ) β.property.1 β.property.2
      exact ⟨U, hU, hunique⟩)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace PlanarEnergyLocal
/-- Planar energy density at fields f, g and derivatives p, q for coupling b. -/
@[expose] noncomputable def densityE (b f g p q : ℝ) : ℝ :=
  p ^ 2 + (1 / 2 : ℝ) * q ^ 2 + g ^ 2 * f ^ 2 +
    (b / 2) * (1 - f ^ 2) ^ 2
end PlanarEnergyLocal

namespace PlanarEnergyLimits
open PlanarEnergyLocal
/-- The interface energy has a unique finite limit after subtracting the bulk term. -/
theorem surface_limit_well_defined (β : Set.Ioo (0 : ℝ) 4) :
    ∃! s : ℝ, Tendsto
      (fun L : ℝ =>
        (∫ y : ℝ in Ioi (-L),
          densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)) -
        (β : ℝ) * L) atTop (𝓝 s) := by sorry
end PlanarEnergyLimits

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Renormalized planar surface energy at coupling β. -/
@[expose] noncomputable def surfaceEnergy
    (β : Set.Ioo (0 : ℝ) 4) : ℝ :=
  Classical.choose
    (PlanarEnergyLimits.surface_limit_well_defined β)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The L² graph of two weak derivatives with no boundary conditions.
The PiLp norm combines the three L² norms in quadrature. -/
@[expose] def IntervalH2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) : Type _ :=
  {z : PiLp 2 (fun _ : Fin 3 => Lp F 2 (volume.restrict (Icc a b))) //
    ∀ (i : Fin 2) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z i.succ t) =
        -(∫ t in Icc a b, deriv φ t • z i.castSucc t)}

/-- Theorem 1.1. Uniform radius and tension expansions and the exact critical values. -/
theorem main_asymptotics :
    (∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let σ := Real.sqrt 2 * surfaceEnergy β
            |R - (Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ) -
              surfaceEnergy β / (2 * (β : ℝ)))| ≤ C / Real.sqrt (n : ℝ) ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              Real.sqrt 2 * surfaceEnergy β * (β : ℝ) ^ (-(1 : ℝ) / 4) *
                Real.sqrt (n : ℝ))| ≤ C ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              σ * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ))| ≤ C) ∧
    (∀ β : Ioo (0 : ℝ) 4, (β : ℝ) = 1 → surfaceEnergy β = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n 1 U →
      (∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V) →
        radialEnergy n 1 U = (n : ℝ)) := by sorry

/-- Theorem 1.2. Window convergence, level positions and widths, both ends and profile tails. -/
theorem asymptotic_shape :
    ∀ β : Ioo (0 : ℝ) 4,
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            ∃ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
              V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
              V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
              ‖V.val‖ ≤ C / R) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∃! y : ℝ, (interfaceOrbit β).1 y = θ) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ n : ℕ, 1 ≤ n →
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
          (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
            ∃! u : ℝ, 0 < u ∧ U.1 u = θ) ∧
    (∀ y₁ y₂ : ℝ, (interfaceOrbit β).1 y₁ < (interfaceOrbit β).1 y₂ → 0 < y₂ - y₁) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            (∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
              0 < u → U.1 u = θ → |u - R - y| ≤ C / R) ∧
            (∀ θ₁ θ₂ : ℝ, ε ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 1 - ε →
              ∀ y₁ y₂ u₁ u₂ : ℝ, (interfaceOrbit β).1 y₁ = θ₁ → (interfaceOrbit β).1 y₂ = θ₂ →
              0 < u₁ → U.1 u₁ = θ₁ → 0 < u₂ → U.1 u₂ = θ₂ →
              |(u₂ - u₁) - (y₂ - y₁)| ≤ C / R)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            a * Real.sqrt (n : ℝ) ≤ R ∧ R ≤ b * Real.sqrt (n : ℝ)) ∧
    (∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y)) ∧
    (∃ Cβ : ℝ, 0 < Cβ ∧
      (∀ α : Ioo (0 : ℝ) (1 / 3), ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
            ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
              |U.1 (R + y) / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
                Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ ε) ∧
      (∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ y : ℝ, L ≤ -y →
        |(interfaceOrbit β).1 y / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ C / |y| ^ 2)) ∧
    (∃ G H δ C Y : ℝ, 0 < G ∧ 0 < H ∧ 0 < δ ∧ 0 < C ∧ ∀ y : ℝ, Y ≤ y →
      |(interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y)) - 1| +
      |(1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)) - 1| ≤
        C * Real.exp (-δ * y)) := by sorry

end GiantVortex
end
end
