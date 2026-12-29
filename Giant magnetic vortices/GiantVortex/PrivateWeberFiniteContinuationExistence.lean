module

public import GiantVortex.PrivateFiniteLinearExistence
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Finite initial-value existence and uniqueness for the actual Weber
coefficient. These helpers neither select nor define a physical Weber mode. -/

public section

open Real Set

namespace GiantVortex.PrivateWeberFiniteContinuationExistence

open PrivateFiniteLinearExistence

@[expose] noncomputable def weberCoefficient (ν t : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((t ^ 2 / 4 - ν / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem weberCoefficient_apply (ν t : ℝ) (z : ℝ × ℝ) :
    weberCoefficient ν t z = (z.2, (t ^ 2 / 4 - ν / 2) * z.1) := rfl

theorem continuous_weberCoefficient (ν : ℝ) : Continuous (weberCoefficient ν) := by
  have hq : Continuous (fun t : ℝ => t ^ 2 / 4 - ν / 2) :=
    ((continuous_id.pow 2).div_const 4).sub continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (continuous_const.prodMk (hq.smul continuous_const))

theorem exists_weber_state_on_Icc (ν : ℝ) {a b : ℝ} (hab : a ≤ b) (z : ℝ × ℝ) :
    ∃ u : ℝ → ℝ × ℝ, u a = z ∧
      ∀ t ∈ Icc a b,
        HasDerivAt (fun s : ℝ => (u s).1) (u t).2 t ∧
        HasDerivAt (fun s : ℝ => (u s).2)
          ((t ^ 2 / 4 - ν / 2) * (u t).1) t := by
  obtain ⟨u, huz, hu⟩ :=
    exists_linear_solution_Icc hab (weberCoefficient ν) (continuous_weberCoefficient ν) z
  refine ⟨u, huz, ?_⟩
  intro t ht
  constructor
  · simpa only [Function.comp_def, weberCoefficient_apply, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht)
  · simpa only [Function.comp_def, weberCoefficient_apply, ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht)

theorem weber_state_unique_Icc (ν : ℝ) {a b : ℝ} (u v : ℝ → ℝ × ℝ)
    (hu : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s : ℝ => (u s).1) (u t).2 (Icc a b) t ∧
      HasDerivWithinAt (fun s : ℝ => (u s).2)
        ((t ^ 2 / 4 - ν / 2) * (u t).1) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s : ℝ => (v s).1) (v t).2 (Icc a b) t ∧
      HasDerivWithinAt (fun s : ℝ => (v s).2)
        ((t ^ 2 / 4 - ν / 2) * (v t).1) (Icc a b) t)
    (hzero : u a = v a) : EqOn u v (Icc a b) := by
  apply linear_solution_unique_Icc (weberCoefficient ν) (continuous_weberCoefficient ν) u v
  · intro t ht
    simpa only [weberCoefficient_apply] using (hu t ht).1.prodMk (hu t ht).2
  · intro t ht
    simpa only [weberCoefficient_apply] using (hv t ht).1.prodMk (hv t ht).2
  · exact hzero

theorem exists_weber_state_to_zero (ν c : ℝ) (hc : c < 0) (z : ℝ × ℝ) :
    ∃ u : ℝ → ℝ × ℝ, u c = z ∧
      ∀ t ∈ Icc c 0,
        HasDerivAt (fun s : ℝ => (u s).1) (u t).2 t ∧
        HasDerivAt (fun s : ℝ => (u s).2)
          ((t ^ 2 / 4 - ν / 2) * (u t).1) t :=
  exists_weber_state_on_Icc ν hc.le z

end GiantVortex.PrivateWeberFiniteContinuationExistence

end
