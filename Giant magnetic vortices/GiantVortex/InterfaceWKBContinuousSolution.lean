module

public import GiantVortex.InterfaceWKBContinuousCorrections
public import GiantVortex.InterfaceWKBUniqueness
public import GiantVortex.TerminalWKBShiftedSolutionOnRay
public import GiantVortex.TerminalWKBShiftedSolutionContinuity
public import GiantVortex.RightRayODEVelocityContinuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual positive normalized limiting branch has jointly continuous
positions and velocities, including the endpoint, on one common parameter ray. -/

public section
open Set Real Filter
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_continuous_limiting_solution (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := fun β => FiniteWeber.model (p β) L (-1) 1
      let Q : J → ℝ → ℝ := fun β t => (interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ) +
        (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2
      ∃ d : J → ℝ → ℝ,
        Continuous (fun z : J × Ici L => d z.1 z.2) ∧
        Continuous (fun z : J × Ici L => derivWithin (d z.1) (Ici L) z.2) ∧
        ∀ β : J, ContDiffOn ℝ 2 (d β) (Ici L) ∧
          (∀ η ∈ Ici L, 0 < d β η) ∧
          (∀ η ∈ Ici L, derivWithin (derivWithin (d β) (Ici L)) (Ici L) η = Q β η * d β η) ∧
          Tendsto (fun η => d β η / D β η) atTop (𝓝 1) ∧
          (∀ η ∈ Ici L, D β η / 2 ≤ d β η ∧ d β η ≤ 3 * D β η / 2) ∧
          (∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ici L) →
            (∀ η ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) η = Q β η * u η) →
            Tendsto (fun η => u η / D β η) atTop (𝓝 1) → EqOn u (d β) (Ici L)) := by
  obtain ⟨L₁, hL₁, hunique⟩ := exists_uniform_unique_limiting_solution J hJ
  obtain ⟨L₂, hL₂, hcontinuous⟩ := exists_uniform_continuous_corrections J hJ
  obtain ⟨C, _hC, htail⟩ := exists_uniform_defect_tail J hJ
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun L hL => ?_⟩
  have hLone : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLtwo : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL₂ : 2 ≤ L := hL₂.trans hLtwo
  let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
  let E : J → ℝ → ℝ := fun β t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
    (3 / 4 : ℝ) * (derivWithin (p β) (Ici L) t) ^ 2 / p β t ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin (p β) (Ici L)) (Ici L) t / p β t
  let Q : J → ℝ → ℝ := fun β t => (interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ) +
    (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2
  obtain ⟨v, hv, hfix⟩ := hcontinuous L hLtwo
  let d : J → ℝ → ℝ := fun β => TerminalWKB.shiftedSolution (TerminalWKB.rightExtension L (p β)) L (v β)
  have hdata : ∀ β : J, ContDiffOn ℝ 2 (d β) (Ici L) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin (d β) (Ici L)) (Ici L) η = Q β η * d β η) ∧
      Tendsto (fun η => d β η / FiniteWeber.model (p β) L (-1) 1 η) atTop (𝓝 1) := by
    intro β
    obtain ⟨hd, hode, ht, _he⟩ := TerminalWKB.shiftedSolution_properties_on_ray
      (limiting_momentum_properties β hL₂).1
      (fun η hη => ((limiting_momentum_properties β hL₂).2 η hη).1)
      (htail β β.property L hL₂).1 ((htail β β.property L hL₂).2 L le_rfl).1 (v β) (hfix β)
    refine ⟨hd, ?_, ht⟩
    exact fun η hη => calc
      derivWithin (derivWithin (d β) (Ici L)) (Ici L) η =
          (sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ)) ^ 2 +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d β η := (hode η hη).trans (by ring)
      _ = Q β η * d β η := congrArg (fun z : ℝ =>
          (z + (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d β η)
        (sq_sqrt (momentum_bounds (β : Ioo (0 : ℝ) 4).property.1 (hL₂.trans hη)
          (inward_gamma_linear_lower β η)).1.le)
  have hdc : Continuous (fun z : J × Ici L => d z.1 z.2) :=
    TerminalWKB.shiftedSolution_joint_continuous (fun β => TerminalWKB.rightExtension L (p β))
      (TerminalWKB.continuous_rightExtension_family p (limiting_symbols_joint_continuous J hJ hL₂).1)
      (fun β x => TerminalWKB.rightExtension_pos
        (fun η hη => ((limiting_momentum_properties β hL₂).2 η hη).1) x) L v hv
  have hQ : Continuous (fun z : J × Ici L => Q z.1 z.2) :=
    let hβ : Continuous (fun z : J × Ici L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    let hr := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg
    (((LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJ).comp hr).pow 2).sub hβ |>.add
      (hβ.mul (((LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ).comp hr).pow 2))
  have hdv : Continuous (fun z : J × Ici L => derivWithin (d z.1) (Ici L) z.2) :=
    RightRayODEVelocityContinuity.velocity_family_joint_continuous d
      (fun β => derivWithin (d β) (Ici L)) (fun β η => Q β η * d β η) hdc (hQ.mul hdc)
      (fun β η hη => ((hdata β).1.differentiableOn (by norm_num) η hη).hasDerivWithinAt)
      (fun β η hη => (((hdata β).1.derivWithin (uniqueDiffOn_Ici L) (by norm_num) :
        ContDiffOn ℝ 1 (derivWithin (d β) (Ici L)) (Ici L)).differentiableOn_one η hη).hasDerivWithinAt.congr_deriv
          ((hdata β).2.1 η hη))
  refine ⟨d, hdc, hdv, fun β => ?_⟩
  obtain ⟨d₀, _hd₀, hpos₀, _hode₀, _ht₀, hcone₀, hu₀⟩ := hunique β β.property L hLone
  have heq : EqOn (d β) d₀ (Ici L) := hu₀ (d β) (hdata β).1 (hdata β).2.1 (hdata β).2.2
  exact ⟨(hdata β).1, fun η hη => (heq hη).symm ▸ hpos₀ η hη,
    (hdata β).2.1, (hdata β).2.2, fun η hη => (heq hη).symm ▸ hcone₀ η hη,
    fun u hu hode ht η hη => (hu₀ u hu hode ht hη).trans (heq hη).symm⟩

end GiantVortex.InterfaceWKB
end
