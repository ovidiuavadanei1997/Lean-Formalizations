module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Literal interface masses and actual compact positive-gap constants.
No stable-stable separation is assumed; beta=1 is an ordinary valid input. -/

public section

open Set

namespace GiantVortex.InterfaceSpectralRates

local notation "P" => Ioo (0 : ℝ) 4

/-- The literal scalar Jacobi masses on the entire valid coupling carrier. -/
@[expose] noncomputable def mass (β : P) : Fin 2 → ℝ :=
  ![Real.sqrt (2 * (β : ℝ)),Real.sqrt 2]

theorem mass_apply (β : P) :
    mass β 0 = Real.sqrt (2 * (β : ℝ)) ∧ mass β 1 = Real.sqrt 2 := ⟨rfl,rfl⟩

/-- Both actual masses are strictly positive for every valid coupling. -/
theorem mass_pos (β : P) (i : Fin 2) : 0 < mass β i := by
  fin_cases i
  · exact Real.sqrt_pos.mpr (mul_pos (by norm_num) β.property.1)
  · exact Real.sqrt_pos.mpr (by norm_num)

/-- Their exact squares give the asymptotic constant diagonal. -/
theorem mass_sq (β : P) : (mass β 0) ^ 2 = 2 * (β : ℝ) ∧ (mass β 1) ^ 2 = 2 :=
  ⟨Real.sq_sqrt (mul_nonneg (by norm_num) β.property.1.le),Real.sq_sqrt (by norm_num)⟩

/-- One finite bound holds on the whole valid coupling interval. -/
theorem mass_lt_twice_sqrt_two (β : P) (i : Fin 2) : mass β i < 2 * Real.sqrt 2 := by
  have hb : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hb2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases i
  · apply (sq_lt_sq₀ (mass_pos β 0).le (by positivity : 0 ≤ 2 * Real.sqrt (2 : ℝ))).mp
    nlinarith only [(mass_sq β).1,β.property.2,hb2]
  · change Real.sqrt (2 : ℝ) < 2 * Real.sqrt 2
    linarith only [hb]

/-- The absolute stable mass difference is strictly below sqrt2 everywhere. -/
theorem mass_gap_lt (β : P) : |mass β 0 - mass β 1| < Real.sqrt 2 := by
  change |mass β 0 - Real.sqrt 2| < Real.sqrt 2
  exact abs_lt.mpr ⟨by linarith only [mass_pos β 0],
    by linarith only [mass_lt_twice_sqrt_two β 0]⟩

theorem continuous_mass : Continuous (mass : P → Fin 2 → ℝ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold mass <;> fun_prop

/-- Positive typed rates, with no off-carrier fallback. -/
@[expose] noncomputable def rates (β : P) : Fin 2 → Ioi (0 : ℝ) :=
  fun i => ⟨mass β i,mass_pos β i⟩

theorem rates_apply (β : P) (i : Fin 2) : (rates β i : ℝ) = mass β i := rfl

theorem continuous_rates : Continuous (rates : P → Fin 2 → Ioi (0 : ℝ)) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_mass).subtype_mk (fun β => mass_pos β i)

/-- Actual compactness produces a common positive lower mass and a strict
off-diagonal rate margin. Empty compact parameter sets are included. -/
theorem exists_uniform_mass_gap (J : Set P) (hJ : IsCompact J) :
    ∃ mStar Δ ell : ℝ, 0 < mStar ∧ 0 ≤ Δ ∧ Δ < ell ∧ ell < Real.sqrt 2 ∧
      ∀ β ∈ J,
        (∀ i : Fin 2, mStar ≤ mass β i ∧ mass β i ≤ 2 * Real.sqrt 2) ∧
        |mass β 0 - mass β 1| ≤ Δ := by
  classical
  have hb : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  by_cases hne : J.Nonempty
  · have hminc : Continuous (fun β : P => min (mass β 0) (mass β 1)) :=
      ((continuous_apply 0).comp continuous_mass).min
        ((continuous_apply 1).comp continuous_mass)
    have hgapc : Continuous (fun β : P => |mass β 0 - mass β 1|) :=
      (((continuous_apply 0).comp continuous_mass).sub
        ((continuous_apply 1).comp continuous_mass)).abs
    obtain ⟨βmin,hβmin,hmin⟩ := hJ.exists_isMinOn hne hminc.continuousOn
    obtain ⟨βgap,hβgap,hmax⟩ := hJ.exists_isMaxOn hne hgapc.continuousOn
    let Δ : ℝ := |mass βgap 0 - mass βgap 1|
    have hΔ : 0 ≤ Δ := abs_nonneg _
    have hΔb : Δ < Real.sqrt 2 := mass_gap_lt βgap
    refine ⟨min (mass βmin 0) (mass βmin 1),Δ,(Real.sqrt 2 + Δ) / 2,
      lt_min (mass_pos βmin 0) (mass_pos βmin 1),hΔ,by linarith,by linarith,?_⟩
    intro β hβ
    refine ⟨?_,hmax hβ⟩
    intro i
    refine ⟨?_,(mass_lt_twice_sqrt_two β i).le⟩
    have hlow := hmin hβ
    fin_cases i
    · exact hlow.trans (min_le_left _ _)
    · exact hlow.trans (min_le_right _ _)
  · refine ⟨Real.sqrt 2,0,Real.sqrt 2 / 2,hb,le_rfl,by linarith,by linarith,?_⟩
    intro β hβ
    exact False.elim (hne ⟨β,hβ⟩)

end GiantVortex.InterfaceSpectralRates

end
