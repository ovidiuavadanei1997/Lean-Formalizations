module

public import GiantVortex.CHMOProfileUniqueness
public import GiantVortex.InterfaceReverseScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniqueness for all literal normalized interface competitors

Each arbitrary pair satisfying the public BVP predicate is inverse-scaled.
Its derivative endpoint is proved from its affine endpoint and actual ODE,
without a sign premise. Raw CHMO uniqueness and the two affine normalizations
give equality. No constructed-germ representation is required of a competitor.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex

/-- Every two classical normalized interface BVP pairs are equal. The
predicate inputs are exactly the public literal BVP, with no qualitative,
germ, derivative-endpoint or inverse-regularity hypothesis added. -/
theorem interface_solution_unique (β : Ioo (0 : ℝ) 4)
    (U V : (ℝ → ℝ) × (ℝ → ℝ))
    (hU : InterfaceSolution β U) (hV : InterfaceSolution β V) : U = V := by
  let ΨU : ℝ → ℝ := fun X => U.1 (-X / Real.sqrt 2)
  let AU : ℝ → ℝ := fun X => U.2 (-X / Real.sqrt 2) / Real.sqrt (β : ℝ)
  let ΨV : ℝ → ℝ := fun X => V.1 (-X / Real.sqrt 2)
  let AV : ℝ → ℝ := fun X => V.2 (-X / Real.sqrt 2) / Real.sqrt (β : ℝ)
  obtain ⟨hΨU, hAU, hΨUode, hAUode, hΨUl, hAUl, hΨUr, hAUaff, hAUr⟩ :=
    chmo_of_interfaceSolution β U hU
  obtain ⟨hΨV, hAV, hΨVode, hAVode, hΨVl, hAVl, hΨVr, hAVaff, hAVr⟩ :=
    chmo_of_interfaceSolution β V hV
  let κ : ℝ := Real.sqrt ((β : ℝ) / 2)
  have hkpos : 0 < κ := Real.sqrt_pos.mpr (by linarith only [β.property.1])
  have hksq : κ ^ 2 = (β : ℝ) / 2 := Real.sq_sqrt (by linarith only [β.property.1])
  have hodeU : ∀ X, deriv (deriv ΨU) X = κ ^ 2 * ΨU X * (ΨU X ^ 2 - 1 + AU X ^ 2) ∧
      deriv (deriv AU) X = ΨU X ^ 2 * AU X := by
    intro X
    exact ⟨by simpa only [hksq] using hΨUode X, hAUode X⟩
  have hodeV : ∀ X, deriv (deriv ΨV) X = κ ^ 2 * ΨV X * (ΨV X ^ 2 - 1 + AV X ^ 2) ∧
      deriv (deriv AV) X = ΨV X ^ 2 * AV X := by
    intro X
    exact ⟨by simpa only [hksq] using hΨVode X, hAVode X⟩
  obtain ⟨hΨeq, hAeq⟩ := CHMOProfileUniqueness.raw_chmo_unique_zero_affine
    κ ΨU AU ΨV AV hkpos hΨU hAU hΨV hAV hodeU hodeV
    hΨUl hΨUr hAUl hAUr hΨVl hΨVr hAVl hAVr hAUaff hAVaff
  have hs₂ : Real.sqrt (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsβ : Real.sqrt (β : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr β.property.1)
  have harg (y : ℝ) : -(-Real.sqrt 2 * y) / Real.sqrt 2 = y := by
    field_simp [hs₂]
  apply Prod.ext
  · funext y
    have heq := congrFun hΨeq (-Real.sqrt 2 * y)
    change U.1 (-(-Real.sqrt 2 * y) / Real.sqrt 2) =
      V.1 (-(-Real.sqrt 2 * y) / Real.sqrt 2) at heq
    simpa only [harg] using heq
  · funext y
    have heq := congrFun hAeq (-Real.sqrt 2 * y)
    change U.2 (-(-Real.sqrt 2 * y) / Real.sqrt 2) / Real.sqrt (β : ℝ) =
      V.2 (-(-Real.sqrt 2 * y) / Real.sqrt 2) / Real.sqrt (β : ℝ) at heq
    rw [harg] at heq
    exact (div_left_inj' hsβ).mp heq

end GiantVortex

end
