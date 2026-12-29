module

public import GiantVortex.RadialCanonicalStateConvergence
public import GiantVortex.RadialLimitC2Convergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Actual fixed-window C² convergence, obtained from Lemma 4.7 and the
radial ODE upgrade. No second-derivative convergence is an input. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem tendstoUniformlyOn_canonical_jets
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
    ∀ T : ℝ, ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
      (fun j y => (![iteratedDeriv k (Φ j) y, iteratedDeriv k (Γ j) y] : Fin 2 → ℝ))
      (fun y => (![iteratedDeriv k (interfaceOrbit β).1 y,
        iteratedDeriv k (interfaceOrbit β).2 y] : Fin 2 → ℝ)) atTop (Icc (-T) T) := by
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  let W : C(ℝ, Fin 4 → ℝ) := ⟨CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2, by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hc.1.continuous
    · exact hc.1.differentiable_deriv_two.continuous
    · exact hc.2.1.continuous
    · exact hc.2.1.differentiable_deriv_two.continuous⟩
  have hs := tendstoUniformlyOn_canonical_states J hJ βs hβJ β hβ n hn hninf U hU hmin
  have hj := c2_convergence_of_uniform_states n hn hninf
    (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
    (fun j => (βs j).property.2.le) β hβ U hU hmin W hs
  simpa only [W, ContinuousMap.coe_mk, CHMOIVP.state, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hj

end GiantVortex.RadialCompactness
end
