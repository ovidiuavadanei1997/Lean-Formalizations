module

public import GiantVortex.InterfaceJacobiRawChannelCoefficients

/-! Literal restrictions and elementary consequences of the full original-ray
coefficient theorem. These conditional helpers select no physical mode. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceRightStableJointRaw

open InterfaceJacobiRawRay InterfaceJacobiCauchyImage
open InterfaceJostGlobalExtension InterfaceJostGlobalModeFacts InterfaceSpectralRates
open InterfaceJacobiRawChannelCoefficients

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Pair" => (ℝ → ℝ) × (ℝ → ℝ)

/-- Literal restriction of an already supplied genuine global state. -/
@[expose] noncomputable def stateRestriction (β : P) (S : ℝ)
    (U : {V : Pair // InterfaceJacobiSolution β V}) : C(Ici S, E) :=
  restrictReal (cauchyState β U)
    ((continuous_iff_continuousAt.mpr fun y =>
      (cauchyState_hasDerivAt β U y).continuousAt).continuousOn)

theorem stateRestriction_apply (β : P) (S : ℝ)
    (U : {V : Pair // InterfaceJacobiSolution β V}) (y : Ici S) :
    stateRestriction β S U y = cauchyState β U (y : ℝ) := rfl

theorem stateRestriction_mem (β : P) (S : ℝ)
    (U : {V : Pair // InterfaceJacobiSolution β V})
    (hU : Tendsto U.val.1 atTop (𝓝 0) ∧ Tendsto U.val.2 atTop (𝓝 0)) :
    stateRestriction β S U ∈ rawRay β S := by
  apply (restrictReal_mem_iff _ _).mpr
  exact ⟨fun y _ => cauchyState_hasDerivAt β U y, hU.1, hU.2⟩

/-- Independence and spanning hold on each entire ORIGINAL typed ray,
including cutoffs before the dimension base time Y. -/
theorem raw_ray_function_frame (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2) (S : ℝ) :
    LinearIndependent ℝ (fun j : Fin 2 => stateRestriction β S (U j)) ∧
      Submodule.span ℝ (range (fun j : Fin 2 => stateRestriction β S (U j))) =
        rawRay β S := by
  have hi := linearIndependent_of_channel_limits β U hlim S
  have hfun : LinearIndependent ℝ (fun j : Fin 2 => stateRestriction β S (U j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply (Fintype.linearIndependent_iff.mp hi) a ?_ i
    have h := congrArg (fun f : C(Ici S, E) => f ⟨S, le_rfl⟩) ha
    simpa only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      stateRestriction_apply, ContinuousMap.zero_apply] using h
  refine ⟨hfun, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨j, rfl⟩
    exact stateRestriction_mem β S (U j) (hU j)
  · intro Z hZ
    obtain ⟨a, hRep, _, _⟩ := exists_raw_ray_coefficients_and_limits
      β Y U hU hlim hd S ⟨Z, hZ⟩
    have hEq : Z = ∑ j : Fin 2, a j • stateRestriction β S (U j) := by
      apply ContinuousMap.ext
      intro y
      simpa only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        stateRestriction_apply] using hRep y
    rw [hEq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))

/-- Zero complete channel coefficients force zero on the whole original
raw carrier. The arbitrary competitor has only literal raw membership. -/
theorem raw_ray_eq_zero_of_zero_channels (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2) (S : ℝ) (Z : rawRay β S)
    (hZero : ∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass β i * t) *
      (![Z.val (projIci S t) 0, Z.val (projIci S t) 1] : Fin 2 → ℝ) i)
      atTop (𝓝 0)) : Z = 0 := by
  obtain ⟨a, hRep, hCoeff, _⟩ :=
    exists_raw_ray_coefficients_and_limits β Y U hU hlim hd S Z
  have ha (i : Fin 2) : a i = 0 := tendsto_nhds_unique (hCoeff i) (hZero i)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  have h := hRep y
  simpa only [Fin.sum_univ_two, ha, zero_smul, add_zero,
    Submodule.coe_zero, ContinuousMap.zero_apply] using h

end GiantVortex.InterfaceRightStableJointRaw

end
