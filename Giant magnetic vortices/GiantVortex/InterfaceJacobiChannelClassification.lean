module

public import GiantVortex.InterfaceJacobiRightFrame
public import GiantVortex.InterfaceJostGlobalModeFacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Conditional whole-global raw channel classification. Actual complete
channel limits are derived for arbitrary raw competitors from the whole-state
representation. No physical mode is selected from leading error conditions. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceJacobiChannelClassification

open InterfaceJacobiCauchyImage InterfaceJacobiRightFrame
open InterfaceJostGlobalExtension InterfaceJostGlobalModeFacts InterfaceSpectralRates

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Pair" => (ℝ → ℝ) × (ℝ → ℝ)

private theorem pair_eq_of_cauchyState_eq (β : P)
    (U V : {W : Pair // InterfaceJacobiSolution β W})
    (h : ∀ y : ℝ, cauchyState β U y = cauchyState β V y) : U = V := by
  apply Subtype.ext
  apply Prod.ext
  · funext y
    exact congrArg (fun z : E => z 0) (h y)
  · funext y
    exact congrArg (fun z : E => z 1) (h y)

/-- A supplied WHOLE-state representation and actual full two-channel
normalizations produce every competitor's own-channel coefficient limits.
No convergence assumption on that competitor is supplied. -/
theorem channel_limits_of_global_representation (β : P)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (W : {V : Pair // InterfaceJacobiSolution β V}) (a : Fin 2 → ℝ)
    (hRep : ∀ y : ℝ, cauchyState β W y = ∑ j : Fin 2, a j • cauchyState β (U j) y) :
    ∀ i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 (a i)) := by
  have hPosition (i : Fin 2) (y : ℝ) :
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i =
        a 0 * (![ (U 0).val.1 y, (U 0).val.2 y] : Fin 2 → ℝ) i +
        a 1 * (![ (U 1).val.1 y, (U 1).val.2 y] : Fin 2 → ℝ) i := by
    have h := hRep y
    rw [Fin.sum_univ_two] at h
    fin_cases i
    · exact congrArg (fun z : E => z 0) h
    · exact congrArg (fun z : E => z 1) h
  intro i
  have h := ((hlim 0 i).const_mul (a 0)).add ((hlim 1 i).const_mul (a 1))
  have hFun : (fun y : ℝ => Real.exp (mass β i * y) *
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i) =
      fun y => a 0 * (Real.exp (mass β i * y) *
        (![ (U 0).val.1 y, (U 0).val.2 y] : Fin 2 → ℝ) i) +
        a 1 * (Real.exp (mass β i * y) *
        (![ (U 1).val.1 y, (U 1).val.2 y] : Fin 2 → ℝ) i) := by
    funext y
    rw [hPosition i y]
    ring
  have hValue : a 0 * (if i = 0 then (1 : ℝ) else 0) +
      a 1 * (if i = 1 then (1 : ℝ) else 0) = a i := by
    fin_cases i <;> simp
  rw [← hFun, hValue] at h
  exact h

/-- Every arbitrary genuine raw GLOBAL competitor has produced complete
channel limits equal to its unique whole-state coefficients. Independence
is DERIVED from the supplied normalization, and raw coefficient uniqueness
is retained without a channel-limit premise on coefficient competitors. -/
theorem exists_global_raw_coefficients_and_limits (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (W : {V : Pair // InterfaceJacobiSolution β V})
    (hW : Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0)) :
    ∃ a : Fin 2 → ℝ,
      (∀ y : ℝ, cauchyState β W y = ∑ j : Fin 2, a j • cauchyState β (U j) y) ∧
      (∀ i : Fin 2, Tendsto (fun y => Real.exp (mass β i * y) *
        (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 (a i))) ∧
      (∀ b : Fin 2 → ℝ,
        (∀ y : ℝ, cauchyState β W y = ∑ j : Fin 2, b j • cauchyState β (U j) y) → b = a) := by
  obtain ⟨a, hRep, hUnique⟩ := existsUnique_global_raw_coefficients β Y U hU
    (linearIndependent_of_channel_limits β U hlim Y) hd W hW
  exact ⟨a, hRep, channel_limits_of_global_representation β U hlim W a hRep, hUnique⟩

/-- A raw global competitor whose two full channel coefficients vanish is
the zero WHOLE PAIR. No derivative limit, bound or constructed-class
restriction is imposed on that competitor. -/
theorem eq_zero_of_zero_channels (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (W : {V : Pair // InterfaceJacobiSolution β V})
    (hW : Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0))
    (hZero : ∀ i : Fin 2, Tendsto (fun y => Real.exp (mass β i * y) *
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 0)) :
    W.val = (0, 0) := by
  obtain ⟨a, hRep, hCoeff, _⟩ := exists_global_raw_coefficients_and_limits β Y U hU hlim hd W hW
  have ha (i : Fin 2) : a i = 0 := tendsto_nhds_unique (hCoeff i) (hZero i)
  have hState (y : ℝ) : cauchyState β W y = 0 := by
    rw [hRep y]
    simp only [Fin.sum_univ_two, ha, zero_smul, add_zero]
  apply Prod.ext
  · funext y
    exact congrArg (fun z : E => z 0) (hState y)
  · funext y
    exact congrArg (fun z : E => z 1) (hState y)

/-- The COMPLETE two-channel delta normalization uniquely determines a
supplied global raw mode as a whole pair. A leading vector/error estimate
alone is not used as a uniqueness criterion. -/
theorem eq_mode_of_channel_limits (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (W : {V : Pair // InterfaceJacobiSolution β V})
    (hW : Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0))
    (j : Fin 2)
    (hWlim : ∀ i : Fin 2, Tendsto (fun y => Real.exp (mass β i * y) *
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i)
      atTop (𝓝 (if i = j then (1 : ℝ) else 0))) :
    W = U j := by
  obtain ⟨a, hRep, hCoeff, _⟩ := exists_global_raw_coefficients_and_limits β Y U hU hlim hd W hW
  have ha : a = fun i => if i = j then (1 : ℝ) else 0 := by
    funext i
    exact tendsto_nhds_unique (hCoeff i) (hWlim i)
  apply pair_eq_of_cauchyState_eq β W (U j)
  intro y
  rw [hRep y, ha]
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- Two supplied normalized GLOBAL raw constructions give exactly the same
whole modes. No new canonical choice or cutoff-indexed physical object is
introduced. The second family is not required to share a construction. -/
theorem normalized_families_eq (β : P) (Y : ℝ)
    (U V : Fin 2 → {W : Pair // InterfaceJacobiSolution β W})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hUlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (hV : ∀ j : Fin 2, Tendsto (V j).val.1 atTop (𝓝 0) ∧
      Tendsto (V j).val.2 atTop (𝓝 0))
    (hVlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (V j).val.1 y, (V j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0))) :
    ∀ j : Fin 2, V j = U j :=
  fun j => eq_mode_of_channel_limits β Y U hU hUlim hd (V j) (hV j) j (hVlim j)

/-- A normalized reconstruction known only on ANY later typed ray identifies
its genuine global raw extension with the SAME original whole mode. All
statements about the auxiliary g stay on its actual carrier IciT. -/
theorem eq_mode_of_later_ray_channel_limits (β : P) (Y : ℝ)
    (U : Fin 2 → {V : Pair // InterfaceJacobiSolution β V})
    (hU : ∀ j : Fin 2, Tendsto (U j).val.1 atTop (𝓝 0) ∧
      Tendsto (U j).val.2 atTop (𝓝 0))
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (W : {V : Pair // InterfaceJacobiSolution β V})
    (hW : Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0))
    (j : Fin 2) (T : ℝ) (g : Ici T → Fin 2 → ℝ)
    (hMatch : ∀ y : Ici T, (![W.val.1 (y : ℝ), W.val.2 (y : ℝ)] : Fin 2 → ℝ) = g y)
    (hg : ∀ i : Fin 2, Tendsto (fun y : ℝ =>
      Real.exp (mass β i * y) * g (projIci T y) i)
      atTop (𝓝 (if i = j then (1 : ℝ) else 0))) :
    W = U j := by
  apply eq_mode_of_channel_limits β Y U hU hlim hd W hW j
  intro i
  have hEq : (fun y : ℝ => Real.exp (mass β i * y) *
      (![W.val.1 y, W.val.2 y] : Fin 2 → ℝ) i) =ᶠ[atTop]
      (fun y : ℝ => Real.exp (mass β i * y) * g (projIci T y) i) := by
    filter_upwards [eventually_ge_atTop T] with y hy
    rw [projIci_of_mem (a := T) (x := y) hy]
    exact congrArg (fun z : Fin 2 → ℝ => Real.exp (mass β i * y) * z i) (hMatch ⟨y, hy⟩)
  exact (tendsto_congr' hEq).mpr (hg i)

end GiantVortex.InterfaceJacobiChannelClassification

end
