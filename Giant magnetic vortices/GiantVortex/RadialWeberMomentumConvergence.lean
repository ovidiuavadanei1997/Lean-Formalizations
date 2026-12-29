module

public import GiantVortex.RadialInwardC2Convergence
public import GiantVortex.FixedWindowCurvatureLimit
public import GiantVortex.WeberSymbolFormulaConvergence
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.NormNum

/-! Uniform convergence of the actual radial square-root momentum on each
fixed interval. The Langer term is retained until its uniform limit is proved. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem tendstoUniformlyOn_canonical_momentum
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    ∀ L : ℝ, 0 ≤ L → ∀ M : ℝ,
      TendstoUniformlyOn
        (fun j η => Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2)))
        (fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ)))
        atTop (Icc L M) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
  dsimp only
  intro L hL M
  have hR (j : ℕ) : 0 < R j :=
    ((radialMagneticRadius_characterization (hn j) (βs j).property.1 (hU j) (hmin j) (R j)).mpr rfl).1
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  have hΓ := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L hL M 0 (by norm_num)).2
  simp only [iteratedDeriv_zero] at hΓ
  have hcurv := ProfileCompactness.tendstoUniformlyOn_inward_inverse_power
    R hR hRinf L M (1 / 4) 2 (by norm_num)
  simp only [div_div] at hcurv
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  exact WeberSymbolConvergence.momentum isCompact_Icc hΓ
    (hc.2.1.continuous.comp continuous_neg).continuousOn hβ hcurv

end GiantVortex.RadialFiniteWeber
end
