module

public import GiantVortex.RadialLimitEquations
public import GiantVortex.RadialFixedLeftJetBounds
public import GiantVortex.RadialLimitC2Convergence
import GiantVortex.GaussianLeftLimit
public import GiantVortex.RadialLocalLimitWeakSigns
public import GiantVortex.InterfaceRightEndpointClassification
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.CHMOIVP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Identification of one common radial limit by the complete normalized
interface characterization. All equations, signs and endpoint clauses are
produced before the uniqueness theorem is used. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem complete_data_of_radial_uniform_limit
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
    ContDiff ℝ 2 (fun y => W y 0) ∧ ContDiff ℝ 2 (fun y => W y 2) ∧
      (∀ T : ℝ, ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
        (fun j y => (![iteratedDeriv k (Φ j) y,iteratedDeriv k (Γ j) y] : Fin 2 → ℝ))
        (fun y => (![iteratedDeriv k (fun x => W x 0) y,
          iteratedDeriv k (fun x => W x 2) y] : Fin 2 → ℝ)) atTop (Icc (-T) T)) ∧
      (∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ L : ℝ, L₀ ≤ L →
          |W (-L) 0| + |deriv (fun x => W x 0) (-L)| ≤ C * Real.exp (-c * L ^ 2) ∧
          |W (-L) 2 - Real.sqrt (β : ℝ) * L| ≤ C * Real.exp (-c * L ^ 2) / (1 + L) ∧
          |deriv (fun x => W x 2) (-L) + Real.sqrt (β : ℝ)| ≤ C * Real.exp (-c * L ^ 2)) ∧
      Tendsto (fun y => W y 0) atBot (𝓝 0) ∧
      Tendsto (deriv (fun y => W y 0)) atBot (𝓝 0) ∧
      Tendsto (fun y => W y 2 + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) ∧
      Tendsto (fun y => deriv (fun x => W x 2) y + Real.sqrt (β : ℝ)) atBot (𝓝 0) ∧
      (∀ y : ℝ, W y = CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 y) ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun j y => (![Φ j y,deriv (Φ j) y,Γ j y,deriv (Γ j) y] : Fin 4 → ℝ))
        (CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2) atTop (Icc (-T) T) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  dsimp only
  intro hW
  have hjet := c2_convergence_of_uniform_states n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) β hβ U hU hmin W hW
  obtain ⟨hφC,hγC,hvel,heq⟩ := interface_equations_of_uniform_states n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) β hβ U hU hmin W hW
  have hp (y : ℝ) (k : ℕ) (hk : k ≤ 2) :=
    (hjet |y| k hk).tendsto_at ⟨neg_abs_le y,le_abs_self y⟩
  have hφ (y : ℝ) : Tendsto (fun j => Φ j y) atTop (𝓝 (W y 0)) := by
    simpa only [iteratedDeriv_zero,Matrix.cons_val_zero] using (hp y 0 (by norm_num)).apply_nhds 0
  have hγ (y : ℝ) : Tendsto (fun j => Γ j y) atTop (𝓝 (W y 2)) := by
    simpa only [iteratedDeriv_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.tail_cons,Matrix.head_cons] using (hp y 0 (by norm_num)).apply_nhds 1
  have hφd (y : ℝ) : Tendsto (fun j => deriv (Φ j) y) atTop (𝓝 (deriv (fun x => W x 0) y)) := by
    simpa only [iteratedDeriv_one,Matrix.cons_val_zero] using (hp y 1 (by norm_num)).apply_nhds 0
  have hγd (y : ℝ) : Tendsto (fun j => deriv (Γ j) y) atTop (𝓝 (deriv (fun x => W x 2) y)) := by
    simpa only [iteratedDeriv_one,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.tail_cons,Matrix.head_cons] using (hp y 1 (by norm_num)).apply_nhds 1
  obtain ⟨L₀,hL₀,c,hc,C,hC,hbounds⟩ := exists_fixed_left_jet_bounds J hJ hJord
  have hleftbounds := hbounds n hn hninf
    (fun j => ⟨(βs j : ℝ),(βs j).property.1⟩) hβJ β hβ U hU hmin
    (fun y => W y 0) (fun y => W y 2) hφ hφd hγ hγd
  have hleftφ : Tendsto (fun y => W y 0) atBot (𝓝 0) := by
    apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := L₀) (C := C) hc
    intro L hL
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hleftbounds L hL).1
  have hleftφd : Tendsto (deriv (fun y => W y 0)) atBot (𝓝 0) := by
    apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := L₀) (C := C) hc
    intro L hL
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hleftbounds L hL).1
  have hleftγ : Tendsto (fun y => W y 2 + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) := by
    apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := L₀) (C := C) hc
    intro L hL
    have hLpos := hL₀.trans_le hL
    have hdiv : C * Real.exp (-c * L ^ 2) / (1 + L) ≤ C * Real.exp (-c * L ^ 2) :=
      div_le_self (mul_pos hC (Real.exp_pos _)).le (by linarith only [hLpos])
    simpa only [mul_neg,← sub_eq_add_neg] using (hleftbounds L hL).2.1.trans hdiv
  have hleftγd : Tendsto (fun y => deriv (fun x => W x 2) y + Real.sqrt (β : ℝ)) atBot (𝓝 0) := by
    apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := L₀) (C := C) hc
    intro L hL
    exact (hleftbounds L hL).2.2
  have hsigns := RadialLimit.weak_signs_of_radial_local_limit n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) U hU hmin (fun y => W y 0) (fun y => W y 2) hφ hφd hγ hγd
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
  have hident (y : ℝ) : W y = CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 y := by
    have hstate : CHMOIVP.state (fun x => W x 0) (fun x => W x 2) y = W y := by
      ext i
      fin_cases i
      · rfl
      · exact (hvel y).1
      · rfl
      · exact (hvel y).2
    rw [hφeq,hγeq] at hstate
    exact hstate.symm
  refine ⟨hφC,hγC,hjet,⟨L₀,hL₀,c,hc,C,hC,hleftbounds⟩,
    hleftφ,hleftφd,hleftγ,hleftγd,hident,?_⟩
  let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun z =>
    ![z.1 0,z.2 0,z.1 1,z.2 1]
  have hA : UniformContinuous A := by
    apply uniformContinuous_pi.mpr
    intro i
    fin_cases i
    · change UniformContinuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 0)
      exact (Pi.uniformContinuous_proj _ 0).comp uniformContinuous_fst
    · change UniformContinuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2 0)
      exact (Pi.uniformContinuous_proj _ 0).comp uniformContinuous_snd
    · change UniformContinuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 1)
      exact (Pi.uniformContinuous_proj _ 1).comp uniformContinuous_fst
    · change UniformContinuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2 1)
      exact (Pi.uniformContinuous_proj _ 1).comp uniformContinuous_snd
  intro T
  have hpairs : TendstoUniformlyOn
      (fun j y => ((![Φ j y,Γ j y] : Fin 2 → ℝ),(![deriv (Φ j) y,deriv (Γ j) y] : Fin 2 → ℝ)))
      (fun y => ((![W y 0,W y 2] : Fin 2 → ℝ),
        (![deriv (fun x => W x 0) y,deriv (fun x => W x 2) y] : Fin 2 → ℝ)))
      atTop (Icc (-T) T) := by
    have h0 := hjet T 0 (by norm_num)
    have h1 := hjet T 1 (by norm_num)
    simp only [iteratedDeriv_zero] at h0
    simp only [iteratedDeriv_one] at h1
    intro V hV
    exact ((h0.prodMk h1) V hV).diag_of_prod
  have hstates := hA.comp_tendstoUniformlyOn hpairs
  change TendstoUniformlyOn
    (fun j y => (![Φ j y,deriv (Φ j) y,Γ j y,deriv (Γ j) y] : Fin 4 → ℝ))
    (CHMOIVP.state (fun x => W x 0) (fun x => W x 2)) atTop (Icc (-T) T) at hstates
  rwa [hφeq,hγeq] at hstates

end GiantVortex.RadialCompactness
end
