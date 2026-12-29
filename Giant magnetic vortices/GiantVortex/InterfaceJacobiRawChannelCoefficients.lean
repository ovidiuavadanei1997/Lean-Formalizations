module

public import GiantVortex.InterfaceJacobiChannelClassification
public import GiantVortex.InterfaceJacobiIVP
public import GiantVortex.InterfaceJacobiRawRay
import Mathlib.Tactic.FinCases

/-! Closed-ray raw channel classification. Global extension, bounds and
coefficient limits are NOT inputs on the original raw competitor. A true
whole-global extension is produced before the global channel theorem is used. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceJacobiRawChannelCoefficients

open InterfaceJacobiRawRay InterfaceJacobiCauchyImage
open InterfaceJostGlobalExtension InterfaceJostGlobalModeFacts InterfaceSpectralRates
open InterfaceJacobiChannelClassification

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Pair" => (ℝ → ℝ) × (ℝ → ℝ)

private theorem exists_global_extension_of_raw (β : P) (S : ℝ) (Z : rawRay β S) :
    ∃ W : {V : Pair // InterfaceJacobiSolution β V},
      (∀ y : Ici S, cauchyState β W (y : ℝ) = Z.val y) ∧
      Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0) := by
  let f : ℝ → E := fun t => Z.val (projIci S t)
  have hf : Continuous f := Z.val.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk (fun t => le_max_left S t))
  rcases (mem_rawRay_iff β S Z.val).mp Z.property with ⟨hD, h0, h1⟩
  have hdf (t : ℝ) (ht : S < t) :
      HasDerivAt f (InterfaceJacobiMatrix.field β t (f t)) t := by
    simpa only [f, projIci_of_mem (a := S) (x := t) ht.le] using hD t ht
  obtain ⟨V, hV, _⟩ := InterfaceJacobiIVP.existsUnique_jacobi_extension_of_right_ray
    β S f hf.continuousOn hdf
  let W : {V : Pair // InterfaceJacobiSolution β V} := ⟨V, hV.1⟩
  have hMatch (y : Ici S) : cauchyState β W (y : ℝ) = Z.val y := by
    simpa only [W, cauchyState_apply, f,
      projIci_of_mem (a := S) (x := (y : ℝ)) y.property] using hV.2 (y : ℝ) y.property
  have hEq0 : W.val.1 =ᶠ[atTop] (fun t : ℝ => Z.val (projIci S t) 0) := by
    filter_upwards [eventually_ge_atTop S] with t ht
    rw [projIci_of_mem (a := S) (x := t) ht]
    exact congrArg (fun z : E => z 0) (hMatch ⟨t, ht⟩)
  have hEq1 : W.val.2 =ᶠ[atTop] (fun t : ℝ => Z.val (projIci S t) 1) := by
    filter_upwards [eventually_ge_atTop S] with t ht
    rw [projIci_of_mem (a := S) (x := t) ht]
    exact congrArg (fun z : E => z 1) (hMatch ⟨t, ht⟩)
  exact ⟨W, hMatch, (tendsto_congr' hEq0).mpr h0, (tendsto_congr' hEq1).mpr h1⟩

private theorem weighted_position_eventuallyEq (β : P) (S : ℝ) (Z : rawRay β S)
    (W : {V : Pair // InterfaceJacobiSolution β V})
    (hMatch : ∀ y : Ici S, cauchyState β W (y : ℝ) = Z.val y) (i : Fin 2) :
    (fun t : ℝ => Real.exp (mass β i * t) *
      (![W.val.1 t, W.val.2 t] : Fin 2 → ℝ) i) =ᶠ[atTop]
    (fun t : ℝ => Real.exp (mass β i * t) *
      (![Z.val (projIci S t) 0, Z.val (projIci S t) 1] : Fin 2 → ℝ) i) := by
  filter_upwards [eventually_ge_atTop S] with t ht
  rw [projIci_of_mem (a := S) (x := t) ht]
  have hPos : (![W.val.1 t, W.val.2 t] : Fin 2 → ℝ) =
      ![Z.val ⟨t, ht⟩ 0, Z.val ⟨t, ht⟩ 1] := by
    ext k
    fin_cases k
    · exact congrArg (fun z : E => z 0) (hMatch ⟨t, ht⟩)
    · exact congrArg (fun z : E => z 1) (hMatch ⟨t, ht⟩)
  exact congrArg (fun z : Fin 2 → ℝ => Real.exp (mass β i * t) * z i) hPos

/-- EVERY original raw closed-ray competitor has unique whole FOUR-state
coefficients and PRODUCED full channel limits. The dimension input concerns
one actual Cauchy range at Y, while S is arbitrary: no S>=Y restriction,
weighted bound, globality, C2 or derivative endpoint is assumed on Z. -/
theorem exists_raw_ray_coefficients_and_limits (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2) (S : ℝ) (Z : rawRay β S) :
    ∃ a : Fin 2 → ℝ,
      (∀ y : Ici S, Z.val y = ∑ j : Fin 2, a j • cauchyState β (U j) (y : ℝ)) ∧
      (∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass β i * t) *
        (![Z.val (projIci S t) 0, Z.val (projIci S t) 1] : Fin 2 → ℝ) i)
        atTop (𝓝 (a i))) ∧
      (∀ b : Fin 2 → ℝ,
        (∀ y : Ici S, Z.val y = ∑ j : Fin 2, b j • cauchyState β (U j) (y : ℝ)) → b = a) := by
  obtain ⟨W, hMatch, hW0, hW1⟩ := exists_global_extension_of_raw β S Z
  obtain ⟨a, hRep, hCoeff, _⟩ :=
    exists_global_raw_coefficients_and_limits β Y U hU hlim hd W ⟨hW0, hW1⟩
  have hRay (y : Ici S) : Z.val y = ∑ j : Fin 2, a j • cauchyState β (U j) (y : ℝ) :=
    (hMatch y).symm.trans (hRep (y : ℝ))
  refine ⟨a, hRay, ?_, ?_⟩
  · intro i
    exact (tendsto_congr' (weighted_position_eventuallyEq β S Z W hMatch i)).mp (hCoeff i)
  · intro b hb
    apply (linearIndependent_of_channel_limits β U hlim S).fintypeLinearCombination_injective
    have hAtS := (hb ⟨S, le_rfl⟩).symm.trans (hRay ⟨S, le_rfl⟩)
    simpa only [Fintype.linearCombination_apply] using hAtS

/-- A fully delta-normalized original raw ray has a PRODUCED genuine global
extension, equal as a WHOLE PAIR to the SAME supplied normalized mode U_j.
The matching covers all4 actual state entries at EVERY original ray point,
including its cutoff. No extension is supplied as a premise. -/
theorem exists_global_extension_eq_mode_of_raw_ray_channels (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2) (S : ℝ) (Z : rawRay β S)
    (j : Fin 2)
    (hZlim : ∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass β i * t) *
      (![Z.val (projIci S t) 0, Z.val (projIci S t) 1] : Fin 2 → ℝ) i)
      atTop (𝓝 (if i = j then (1 : ℝ) else 0))) :
    ∃ W : {V : Pair // InterfaceJacobiSolution β V},
      W = U j ∧ ∀ y : Ici S, cauchyState β W (y : ℝ) = Z.val y := by
  obtain ⟨W, hMatch, hW0, hW1⟩ := exists_global_extension_of_raw β S Z
  have hWlim (i : Fin 2) : Tendsto (fun y => Real.exp (mass β i * y) *
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i)
      atTop (𝓝 (if i = j then (1 : ℝ) else 0)) :=
    (tendsto_congr' (weighted_position_eventuallyEq β S Z W hMatch i)).mpr (hZlim i)
  exact ⟨W, eq_mode_of_channel_limits β Y U hU hlim hd W ⟨hW0, hW1⟩ j hWlim, hMatch⟩

end GiantVortex.InterfaceJacobiRawChannelCoefficients

end
