module

public import GiantVortex.RadialLimitEquations
public import GiantVortex.RadialLeftLimit
public import GiantVortex.RadialLocalLimitWeakSigns
public import GiantVortex.InterfaceRightEndpointClassification
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.CHMOIVP
import Mathlib.Tactic.FinCases

/-! Identification of one common radial limit by the complete normalized
interface characterization. All equations, signs and endpoint clauses are
produced before the uniqueness theorem is used. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem canonical_state_of_radial_uniform_limit
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) (hJord : OrdConnected J)
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, (⟨(βs j : ℝ),(βs j).property.1⟩ : Ioi (0 : ℝ)) ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V)
    (W : C(ℝ, Fin 4 → ℝ)) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
    let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
    (∀ T : ℝ, TendstoUniformlyOn
      (fun j y => (![Φ j y, deriv (Φ j) y, Γ j y, deriv (Γ j) y] : Fin 4 → ℝ))
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) →
    ∀ y : ℝ, W y = CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 y := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  dsimp only
  intro hW
  obtain ⟨hφC,hγC,hvel,heq⟩ := interface_equations_of_uniform_states n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) β hβ U hU hmin W hW
  have hp (y : ℝ) : Tendsto
      (fun j => (![Φ j y,deriv (Φ j) y,Γ j y,deriv (Γ j) y] : Fin 4 → ℝ))
      atTop (𝓝 (W y)) := (hW |y|).tendsto_at ⟨neg_abs_le y,le_abs_self y⟩
  have hφ (y : ℝ) : Tendsto (fun j => Φ j y) atTop (𝓝 (W y 0)) :=
    (hp y).apply_nhds 0
  have hγ (y : ℝ) : Tendsto (fun j => Γ j y) atTop (𝓝 (W y 2)) :=
    (hp y).apply_nhds 2
  have hφd (y : ℝ) : Tendsto (fun j => deriv (Φ j) y) atTop (𝓝 (deriv (fun x => W x 0) y)) := by
    rw [(hvel y).1]
    exact (hp y).apply_nhds 1
  have hγd (y : ℝ) : Tendsto (fun j => deriv (Γ j) y) atTop (𝓝 (deriv (fun x => W x 2) y)) := by
    rw [(hvel y).2]
    exact (hp y).apply_nhds 3
  have hsigns := RadialLimit.weak_signs_of_radial_local_limit n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) U hU hmin (fun y => W y 0) (fun y => W y 2) hφ hφd hγ hγd
  obtain ⟨hleftφ,hleftγ⟩ := left_endpoints_of_pointwise_radial_limit J hJ hJord n hn hninf
    (fun j => ⟨(βs j : ℝ),(βs j).property.1⟩) hβJ β hβ U hU hmin
    (fun y => W y 0) (fun y => W y 2) hφ hγ
  obtain ⟨hrightφ,hrightγ,_hφdright,_hγdright⟩ :=
    InterfaceEndpoint.right_limits_of_interface_equations β.property.1 hφC hγC
      (fun y => (heq y).1) (fun y => (heq y).2) (fun y => (hsigns y).1)
      (fun y => (hsigns y).2.1) (fun y => (hsigns y).2.2.1)
      (fun y => (hsigns y).2.2.2.1) (fun y => (hsigns y).2.2.2.2) hleftφ hleftγ
  have hsolution : InterfaceSolution β ((fun y => W y 0),(fun y => W y 2)) :=
    ⟨hφC,hγC,fun y => (heq y).1,fun y => (heq y).2,hleftφ,hleftγ,hrightφ,hrightγ⟩
  have hpair := ((interfaceOrbit_characterization β).1 _).mp hsolution
  have hφeq : (fun y => W y 0) = (interfaceOrbit β).1 := congrArg Prod.fst hpair
  have hγeq : (fun y => W y 2) = (interfaceOrbit β).2 := congrArg Prod.snd hpair
  intro y
  have hstate : CHMOIVP.state (fun x => W x 0) (fun x => W x 2) y = W y := by
    ext i
    fin_cases i
    · rfl
    · exact (hvel y).1
    · rfl
    · exact (hvel y).2
  rw [hφeq,hγeq] at hstate
  exact hstate.symm

end GiantVortex.RadialCompactness
end
