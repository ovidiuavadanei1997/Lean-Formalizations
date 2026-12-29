module

public import GiantVortex.Frozen.InterfaceSolutionV1
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Filter Set MeasureTheory
open scoped Topology

namespace GiantVortex.Interface

/-- The literal Hamiltonian expression in the proof of `thm:interface`. -/
@[expose] noncomputable def hamiltonian (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) (y : ℝ) : ℝ :=
  (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 -
    U.2 y ^ 2 * U.1 y ^ 2 - (β / 2) * (1 - U.1 y ^ 2) ^ 2

/-- The two interface ODEs make the derivative of the Hamiltonian vanish. -/
theorem hasDerivAt_hamiltonian_zero {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (y : ℝ) :
    HasDerivAt (hamiltonian β U) 0 y := by
  rcases hU with ⟨hφ, hγ, hφode, hγode, _, _, _, _⟩
  have hφ₀ := (hφ.differentiable (by decide) y).hasDerivAt
  have hγ₀ := (hγ.differentiable (by decide) y).hasDerivAt
  have hφ₁ := (hφ.differentiable_deriv_two y).hasDerivAt
  have hγ₁ := (hγ.differentiable_deriv_two y).hasDerivAt
  have hD := (((hφ₁.pow 2).add ((hγ₁.pow 2).const_mul (1 / 2 : ℝ))).sub
    ((hγ₀.pow 2).mul (hφ₀.pow 2))).sub
      ((((hasDerivAt_const y (1 : ℝ)).sub (hφ₀.pow 2)).pow 2).const_mul
        ((β : ℝ) / 2))
  convert hD using 1
  · rfl
  · rw [hφode y, hγode y]
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring

/-- Every supplied normalized interface solution has a constant Hamiltonian. -/
theorem hamiltonian_const {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (x y : ℝ) :
    hamiltonian β U x = hamiltonian β U y := by
  exact is_const_of_deriv_eq_zero
    (fun z => (hasDerivAt_hamiltonian_zero hU z).differentiableAt)
    (fun z => (hasDerivAt_hamiltonian_zero hU z).deriv) x y

/-- On the real half-line, a finite limit of an integrable function is zero. -/
theorem limit_zero_of_integrableOn_Ioi {f : ℝ → ℝ} {a l : ℝ}
    (hf : IntegrableOn f (Ioi a)) (hl : Tendsto f atTop (𝓝 l)) : l = 0 := by
  apply IntegrableAtFilter.eq_zero_of_tendsto
    (show IntegrableAtFilter f atTop volume from ⟨Ioi a, Ioi_mem_atTop a, hf⟩) ?_ hl
  intro s hs
  rcases mem_atTop_sets.1 hs with ⟨b, hb⟩
  rw [← top_le_iff, ← Real.volume_Ici (a := b)]
  exact measure_mono hb

/-- Convexity, nonpositive slope, and a finite endpoint limit force the
magnetic derivative of a supplied solution to tend to zero. -/
theorem tendsto_gauge_deriv_zero {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U)
    (hγ' : ∀ y, deriv U.2 y ≤ 0) (hγ'' : ∀ y, 0 ≤ deriv (deriv U.2) y) :
    Tendsto (deriv U.2) atTop (𝓝 0) := by
  have hγ : ContDiff ℝ 2 U.2 := hU.2.1
  have hlim : Tendsto U.2 atTop (𝓝 0) := hU.2.2.2.2.2.2.2
  have hmono : Monotone (deriv U.2) :=
    monotone_of_deriv_nonneg hγ.differentiable_deriv_two hγ''
  have hbdd : BddAbove (Set.range (deriv U.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hγ' y
  have hderivlim := tendsto_atTop_ciSup hmono hbdd
  have hint : IntegrableOn (deriv U.2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos'
      (fun y _ => (hγ.differentiable (by decide) y).hasDerivAt)
      (fun y _ => hγ' y) hlim
  have hz := limit_zero_of_integrableOn_Ioi hint hderivlim
  simpa only [hz] using hderivlim

theorem hamiltonian_zero_of_monotone_solution {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U)
    (hφ' : ∀ y, 0 ≤ deriv U.1 y) (hγ' : ∀ y, deriv U.2 y ≤ 0)
    (hγ'' : ∀ y, 0 ≤ deriv (deriv U.2) y) (y : ℝ) :
    hamiltonian β U y = 0 := by
  have hφ : ContDiff ℝ 2 U.1 := hU.1
  have hφlim : Tendsto U.1 atTop (𝓝 1) := hU.2.2.2.2.2.2.1
  have hγlim : Tendsto U.2 atTop (𝓝 0) := hU.2.2.2.2.2.2.2
  have hγderiv := tendsto_gauge_deriv_zero hU hγ' hγ''
  have hpotential : Tendsto
      (fun x => U.2 x ^ 2 * U.1 x ^ 2 + ((β : ℝ) / 2) * (1 - U.1 x ^ 2) ^ 2)
      atTop (𝓝 0) := by
    convert ((hγlim.pow 2).mul (hφlim.pow 2)).add
      (((tendsto_const_nhds.sub (hφlim.pow 2)).pow 2).const_mul ((β : ℝ) / 2)) using 1
    norm_num
  have hφsq : Tendsto (fun x => (deriv U.1 x) ^ 2) atTop
      (𝓝 (hamiltonian β U y)) := by
    have h := ((tendsto_const_nhds (x := hamiltonian β U y)).add hpotential).sub
      ((hγderiv.pow 2).const_mul (1 / 2 : ℝ))
    convert h using 1
    · funext x
      have hc := hamiltonian_const hU x y
      change (deriv U.1 x) ^ 2 =
        hamiltonian β U y +
          (U.2 x ^ 2 * U.1 x ^ 2 + ((β : ℝ) / 2) * (1 - U.1 x ^ 2) ^ 2) -
          (1 / 2 : ℝ) * (deriv U.2 x) ^ 2
      dsimp only [hamiltonian]
      dsimp only [hamiltonian] at hc
      linarith only [hc]
    · simp only [add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  have hφderiv : Tendsto (deriv U.1) atTop (𝓝 (Real.sqrt (hamiltonian β U y))) := by
    convert hφsq.sqrt using 1
    funext x
    exact (Real.sqrt_sq (hφ' x)).symm
  have hint : IntegrableOn (deriv U.1) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => (hφ.differentiable (by decide) x).hasDerivAt)
      (fun x _ => hφ' x) hφlim
  have hz := limit_zero_of_integrableOn_Ioi hint hφderiv
  have hφderivzero : Tendsto (deriv U.1) atTop (𝓝 0) := by
    simpa only [hz] using hφderiv
  have hH : Tendsto (hamiltonian β U) atTop (𝓝 0) := by
    unfold hamiltonian
    convert (((hφderivzero.pow 2).add ((hγderiv.pow 2).const_mul (1 / 2 : ℝ))).sub
      ((hγlim.pow 2).mul (hφlim.pow 2))).sub
      (((tendsto_const_nhds.sub (hφlim.pow 2)).pow 2).const_mul ((β : ℝ) / 2)) using 1
    norm_num
  have hc : Tendsto (hamiltonian β U) atTop (𝓝 (hamiltonian β U y)) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun x => hamiltonian_const hU y x)
  exact tendsto_nhds_unique hc hH

end GiantVortex.Interface

end
