module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Topology.Order.Compact
import GiantVortex.RadialProfileCompactness
import GiantVortex.RadialCompleteLimitData
import GiantVortex.PositiveParameterInterval
import GiantVortex.UniformSubsequenceCriterion
import GiantVortex.InterfaceParameterWindow
import GiantVortex.InterfaceParameterLimit
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! The manuscript's subsequence compactness and boundary identification
argument, followed by uniqueness of every cluster and compact-parameter
continuity of the canonical interface. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal

private theorem compact_upper_parameter_bound
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ B : ℝ, 0 < B ∧ B < 4 ∧ ∀ β ∈ K, (β : ℝ) ≤ B := by
  obtain ⟨δ,hδ,hδK⟩ := hK.exists_forall_le'
    ((continuous_const.sub continuous_subtype_val).continuousOn :
      ContinuousOn (fun β : Ioo (0 : ℝ) 4 => 4 - (β : ℝ)) K)
    (fun β _ => sub_pos.mpr β.property.2)
  obtain ⟨β₀,hβ₀⟩ := hne
  have hβB : ∀ β ∈ K, (β : ℝ) ≤ 4 - δ := by
    intro β hβ
    have hh : δ ≤ 4 - (β : ℝ) := hδK β hβ
    linarith only [hh]
  refine ⟨4 - δ,β₀.property.1.trans_le (hβB β₀ hβ₀),?_,hβB⟩
  linarith only [hδ]

private theorem compact_parameter_convergence :
    ∀ K : Set (Ioo (0 : ℝ) 4), IsCompact K →
      ∀ β : ℕ → Ioo (0 : ℝ) 4, (∀ j, β j ∈ K) →
      ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) (β j) (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) (β j) V →
        radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (β j).property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit (β j)).1 y| + |Γ j y - (interfaceOrbit (β j)).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit (β j)).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit (β j)).2 y| < ε := by
  intro K hK β hβK n hn hninf U hU hmin
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (β j).property.1 (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  dsimp only
  intro M _hM ε hε
  obtain ⟨b,a,hb,ha,hba,hbK⟩ := InterfaceParameterWindow.exists_common_bounds K hK.closure
  have hbβ (j : ℕ) : b ≤ (β j : ℝ) := hbK (β j) (subset_closure (hβK j))
  obtain ⟨B,hB,hB4,hBK⟩ := compact_upper_parameter_bound K hK ⟨β 0,hβK 0⟩
  have hβB (j : ℕ) : (β j : ℝ) ≤ B := hBK (β j) (hβK j)
  let J : Set (Ioi (0 : ℝ)) := Icc ⟨b,hb⟩ ⟨B,hB⟩
  have hJ : IsCompact J := RadialCompactness.isCompact_positive_parameter_Icc _ _
  have hJord : OrdConnected J := ordConnected_Icc
  have hβJ (j : ℕ) : (⟨(β j : ℝ),(β j).property.1⟩ : Ioi (0 : ℝ)) ∈ J :=
    ⟨hbβ j,hβB j⟩
  let V : ℕ → ℝ → Fin 4 → ℝ := fun j y =>
    (![Φ j y,deriv (Φ j) y,Γ j y,deriv (Γ j) y] : Fin 4 → ℝ) -
      CHMOIVP.state (interfaceOrbit (β j)).1 (interfaceOrbit (β j)).2 y
  have hlim : TendstoUniformlyOn V (fun _ => 0) atTop (Icc (-M) M) := by
    apply LocalStateLimit.tendstoUniformlyOn_of_subseq
    intro ns hns
    obtain ⟨βstar,_hβstarK,κ,hκ,hβκ⟩ := hK.tendsto_subseq (fun j => hβK (ns j))
    let ns1 : ℕ → ℕ := ns ∘ κ
    have hn1 : Tendsto (fun j => n (ns1 j)) atTop atTop :=
      hninf.comp (hns.comp hκ.tendsto_atTop)
    obtain ⟨W,τ,hτ,hW⟩ := RadialCompactness.exists_subseq_uniform_states b hb
      (fun j => n (ns1 j)) (fun j => hn (ns1 j)) hn1
      (fun j => (β (ns1 j) : ℝ)) (fun j => hbβ (ns1 j))
      (fun j => (hβB (ns1 j)).trans hB4.le)
      (fun j => U (ns1 j)) (fun j => hU (ns1 j)) (fun j => hmin (ns1 j))
    let ns2 : ℕ → ℕ := ns1 ∘ τ
    have hn2 : Tendsto (fun j => n (ns2 j)) atTop atTop := hn1.comp hτ.tendsto_atTop
    have hβ2 : Tendsto (fun j => (β (ns2 j) : ℝ)) atTop (𝓝 (βstar : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hβκ).comp hτ.tendsto_atTop
    obtain ⟨_hφC,_hγC,_hjet,_hleftdata,_hleftφ,_hleftφd,_hleftγ,_hleftγd,_hident,hactualall⟩ :=
      RadialCompactness.complete_data_of_radial_uniform_limit J hJ hJord
      (fun j => n (ns2 j)) (fun j => hn (ns2 j)) hn2
      (fun j => β (ns2 j)) (fun j => hβJ (ns2 j)) βstar hβ2
      (fun j => U (ns2 j)) (fun j => hU (ns2 j)) (fun j => hmin (ns2 j)) W hW
    have hcanonical := InterfaceParameterLimit.tendstoUniformlyOn_states_of_tendsto_parameters
      hb ha hba (fun j => β (ns2 j)) βstar (fun j => interfaceOrbit (β (ns2 j)))
      (fun j => hbβ (ns2 j))
      (fun j => ((interfaceOrbit_characterization (β (ns2 j))).1 _).mpr rfl) hβ2 M
    have hactual := hactualall M
    refine ⟨κ ∘ τ,?_⟩
    have hdiff := hactual.sub hcanonical
    change TendstoUniformlyOn (fun j => V (ns (κ (τ j))))
      (fun y => CHMOIVP.state (interfaceOrbit βstar).1 (interfaceOrbit βstar).2 y -
        CHMOIVP.state (interfaceOrbit βstar).1 (interfaceOrbit βstar).2 y)
      atTop (Icc (-M) M) at hdiff
    simpa only [Function.comp_def,sub_self] using hdiff
  have hsmall := (Metric.tendstoUniformlyOn_iff.mp hlim) (ε / 4) (by positivity)
  filter_upwards [hsmall] with j hj
  intro y hy
  have hv : ‖V j y‖ < ε / 4 := by simpa only [dist_zero_left] using hj y hy
  have h0 := (norm_le_pi_norm (V j y) (0 : Fin 4)).trans_lt hv
  have h1 := (norm_le_pi_norm (V j y) (1 : Fin 4)).trans_lt hv
  have h2 := (norm_le_pi_norm (V j y) (2 : Fin 4)).trans_lt hv
  have h3 := (norm_le_pi_norm (V j y) (3 : Fin 4)).trans_lt hv
  change |Φ j y - (interfaceOrbit (β j)).1 y| < ε / 4 at h0
  change |deriv (Φ j) y - deriv (interfaceOrbit (β j)).1 y| < ε / 4 at h1
  change |Γ j y - (interfaceOrbit (β j)).2 y| < ε / 4 at h2
  change |deriv (Γ j) y - deriv (interfaceOrbit (β j)).2 y| < ε / 4 at h3
  linarith only [h0,h1,h2,h3]

theorem qualitative_boundary_v1 :
    (∀ β : Ioo (0 : ℝ) 4, ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit β).1 y| + |Γ j y - (interfaceOrbit β).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit β).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit β).2 y| < ε) ∧
    (∀ K : Set (Ioo (0 : ℝ) 4), IsCompact K →
      ∀ β : ℕ → Ioo (0 : ℝ) 4, (∀ j, β j ∈ K) →
      ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) (β j) (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) (β j) V →
        radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (β j).property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit (β j)).1 y| + |Γ j y - (interfaceOrbit (β j)).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit (β j)).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit (β j)).2 y| < ε) := by
  constructor
  · intro β n hn hninf U hU hmin
    exact compact_parameter_convergence {β} isCompact_singleton
      (fun _ => β) (fun _ => mem_singleton β) n hn hninf U hU hmin
  · exact compact_parameter_convergence

end GiantVortex.Internal
end
