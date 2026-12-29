module

public import GiantVortex.Frozen.QualitativeBoundaryV1
public import GiantVortex.InterfaceParameterLimit
public import GiantVortex.InterfaceParameterWindow
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The actual translated states converge to the canonical state at the
limiting coupling. This combines the certified boundary theorem with the
already constructed parameter continuity of the canonical interface. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem tendstoUniformlyOn_canonical_states
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
    let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
    ∀ T : ℝ, TendstoUniformlyOn (fun j => CHMOIVP.state (Φ j) (Γ j))
      (CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2) atTop (Icc (-T) T) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  dsimp only
  obtain ⟨b, a, hb, ha, hba, hbJ⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  have hc := InterfaceParameterLimit.tendstoUniformlyOn_states_of_tendsto_parameters
    hb ha hba βs β (fun j => interfaceOrbit (βs j))
    (fun j => hbJ (βs j) (subset_closure (hβJ j)))
    (fun j => ((interfaceOrbit_characterization (βs j)).1 _).mpr rfl) hβ
  have hq := qualitative_boundary_convergence.2 J hJ βs hβJ n hn hninf U hU hmin
  intro T
  have hd : TendstoUniformlyOn
      (fun j y => CHMOIVP.state (Φ j) (Γ j) y -
        CHMOIVP.state (interfaceOrbit (βs j)).1 (interfaceOrbit (βs j)).2 y)
      (fun _ => 0) atTop (Icc (-T) T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hq |T| (abs_nonneg T) ε hε] with j hj
    intro y hy
    have hh := hj y ⟨(neg_le_neg (le_abs_self T)).trans hy.1, hy.2.trans (le_abs_self T)⟩
    change |Φ j y - (interfaceOrbit (βs j)).1 y| +
      |Γ j y - (interfaceOrbit (βs j)).2 y| +
      |deriv (Φ j) y - deriv (interfaceOrbit (βs j)).1 y| +
      |deriv (Γ j) y - deriv (interfaceOrbit (βs j)).2 y| < ε at hh
    rw [dist_zero_left]
    apply (pi_norm_lt_iff hε).mpr
    intro i
    fin_cases i
    · change |Φ j y - (interfaceOrbit (βs j)).1 y| < ε
      linarith only [hh, abs_nonneg (Γ j y - (interfaceOrbit (βs j)).2 y),
        abs_nonneg (deriv (Φ j) y - deriv (interfaceOrbit (βs j)).1 y),
        abs_nonneg (deriv (Γ j) y - deriv (interfaceOrbit (βs j)).2 y)]
    · change |deriv (Φ j) y - deriv (interfaceOrbit (βs j)).1 y| < ε
      linarith only [hh, abs_nonneg (Φ j y - (interfaceOrbit (βs j)).1 y),
        abs_nonneg (Γ j y - (interfaceOrbit (βs j)).2 y),
        abs_nonneg (deriv (Γ j) y - deriv (interfaceOrbit (βs j)).2 y)]
    · change |Γ j y - (interfaceOrbit (βs j)).2 y| < ε
      linarith only [hh, abs_nonneg (Φ j y - (interfaceOrbit (βs j)).1 y),
        abs_nonneg (deriv (Φ j) y - deriv (interfaceOrbit (βs j)).1 y),
        abs_nonneg (deriv (Γ j) y - deriv (interfaceOrbit (βs j)).2 y)]
    · change |deriv (Γ j) y - deriv (interfaceOrbit (βs j)).2 y| < ε
      linarith only [hh, abs_nonneg (Φ j y - (interfaceOrbit (βs j)).1 y),
        abs_nonneg (Γ j y - (interfaceOrbit (βs j)).2 y),
        abs_nonneg (deriv (Φ j) y - deriv (interfaceOrbit (βs j)).1 y)]
  have ht := hd.add (hc T)
  change TendstoUniformlyOn (fun j y =>
    (CHMOIVP.state (Φ j) (Γ j) y -
      CHMOIVP.state (interfaceOrbit (βs j)).1 (interfaceOrbit (βs j)).2 y) +
      CHMOIVP.state (interfaceOrbit (βs j)).1 (interfaceOrbit (βs j)).2 y)
    (fun y => 0 + CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 y)
    atTop (Icc (-T) T) at ht
  simpa only [sub_add_cancel, zero_add] using ht

end GiantVortex.RadialCompactness
end
