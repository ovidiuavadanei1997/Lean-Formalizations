module

public import GiantVortex.CHMOReducedCoordinates
public import Mathlib.Analysis.Real.Sqrt
import GiantVortex.CHMOBVPEnergy
import GiantVortex.CHMOScalarMonotonicity
import GiantVortex.CHMONormalEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual reduced BVP of every raw classical CHMO competitor

The positive coordinate is the typed gauge-square coordinate. Auxiliary real
realizations are chosen only locally in the existence proof, for the real
calculus and one-sided boundary limits required by the reduced uniqueness
theorem. No meaning is assigned to their nonpositive arguments. Global signs,
normal gauge divergence, the superconducting derivative limit, and the exact
energy are consequences of the raw classical BVP data.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOReducedBVP

open CHMOReducedCoordinates

/-- Order comparison with every actual gauge-square value forces the inverse
to minus infinity as the positive coordinate approaches zero. -/
theorem inverse_realization_tendsto_zero_right (d : PositiveGauge) (v : ℝ → ℝ)
    (hv : ∀ R (hR : 0 < R), v R = coordinateInverse d ⟨R, hR⟩) :
    Tendsto v (𝓝[>] (0 : ℝ)) atBot := by
  apply tendsto_atBot.mpr
  intro B
  have hδ : 0 < d.profile B ^ 2 := sq_pos_of_pos (d.positive B)
  filter_upwards [Ioo_mem_nhdsGT hδ] with R hR
  apply (coordinateMap_strictMono d).le_iff_le.mp
  rw [hv R hR.1, coordinateMap_inverse]
  exact hR.2.le

/-- Order comparison with every actual gauge-square value forces the inverse
to plus infinity as the positive coordinate tends to infinity. -/
theorem inverse_realization_tendsto_atTop (d : PositiveGauge) (v : ℝ → ℝ)
    (hv : ∀ R (hR : 0 < R), v R = coordinateInverse d ⟨R, hR⟩) :
    Tendsto v atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (d.profile B ^ 2)] with R hR
  have hRpos : 0 < R := (sq_pos_of_pos (d.positive B)).trans_le hR
  apply (coordinateMap_strictMono d).le_iff_le.mp
  rw [hv R hRpos, coordinateMap_inverse]
  exact hR

private theorem reduced_equation_of_energy (κ p dp a da : ℝ)
    (ha : a ≠ 0) (hda : da ≠ 0)
    (he : dp ^ 2 + κ ^ 2 * (da ^ 2 - p ^ 4 / 2 + p ^ 2 - p ^ 2 * a ^ 2) = κ ^ 2 / 2) :
    a ^ 2 * (p * dp / (a * da)) ^ 2 + κ ^ 2 * p ^ 2 =
      (κ ^ 2 / da ^ 2) * ((1 / 2 : ℝ) * (1 - p ^ 2) ^ 2 + a ^ 2 * p ^ 2) * p ^ 2 := by
  have he' : dp ^ 2 + κ ^ 2 * da ^ 2 =
      κ ^ 2 * ((1 / 2 : ℝ) * (1 - p ^ 2) ^ 2 + a ^ 2 * p ^ 2) := by
    linear_combination he
  calc
    a ^ 2 * (p * dp / (a * da)) ^ 2 + κ ^ 2 * p ^ 2 =
        (p ^ 2 / da ^ 2) * (dp ^ 2 + κ ^ 2 * da ^ 2) := by
      field_simp [ha, hda]
    _ = (p ^ 2 / da ^ 2) *
        (κ ^ 2 * ((1 / 2 : ℝ) * (1 - p ^ 2) ^ 2 + a ^ 2 * p ^ 2)) := by rw [he']
    _ = _ := by ring

/-- Every supplied raw global classical CHMO competitor produces its actual
positive, increasing, strictly concave C² reduced BVP, with the exact reduced
equation, both source endpoint values, and all three coordinate identities.
No sign, energy, germ representation, or inverse regularity is an outer premise. -/
theorem exists_reduced_bvp_of_raw_chmo (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ X : ℝ,
      deriv (deriv Ψ) X = κ ^ 2 * Ψ X * (Ψ X ^ 2 - 1 + A X ^ 2) ∧
      deriv (deriv A) X = Ψ X ^ 2 * A X)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hAright : Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2))) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ioi 0) ∧
      (∀ R : ℝ, 0 < R → 0 < u R) ∧
      (∀ R : ℝ, 0 < R → 0 < deriv u R) ∧
      (∀ R : ℝ, 0 < R → deriv (deriv u) R < 0) ∧
      (∀ R : ℝ, 0 < R → R * (deriv (deriv u) R) ^ 2 + κ ^ 2 * deriv u R =
        (κ ^ 2 / u R) * ((1 / 2 : ℝ) * (1 - deriv u R) ^ 2 + R * deriv u R) * deriv u R) ∧
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto u atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ X : ℝ, u (A X ^ 2) = deriv A X ^ 2 ∧
        deriv u (A X ^ 2) = Ψ X ^ 2 ∧
        deriv (deriv u) (A X ^ 2) = Ψ X * deriv Ψ X / (A X * deriv A X) := by
  classical
  have hh : 0 < 1 / Real.sqrt (2 : ℝ) := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ (1 / Real.sqrt 2) Ψ A
    hκ hh hΨ hA hode hΨleft hΨright hAleft hAright
  have hAinf := (CHMO.gauge_tendsto_atTop_of_positive_global_solution Ψ A hA
    (fun X => (hode X).2) (fun X => (hs X).1) (fun X => (hs X).2.2.2.1)
    (fun X => (hs X).2.2.2.2.1)).2
  let d : PositiveGauge := ⟨A, hA, (fun X => (hs X).2.2.2.1),
    (fun X => (hs X).2.2.2.2.1), hAleft, hAinf⟩
  let v : ℝ → ℝ := fun R => if hR : 0 < R then coordinateInverse d ⟨R, hR⟩ else 0
  let u : ℝ → ℝ := fun R => if hR : 0 < R then reducedGauge d ⟨R, hR⟩ else 0
  have hv : ∀ R (hR : 0 < R), v R = coordinateInverse d ⟨R, hR⟩ := by
    intro R hR
    simp only [v, dite_eq_left hR]
  have hu : ∀ R (hR : 0 < R), u R = reducedGauge d ⟨R, hR⟩ := by
    intro R hR
    simp only [u, dite_eq_left hR]
  have hgauge : ∀ X, deriv (deriv d.profile) X = Ψ X ^ 2 * d.profile X :=
    fun X => (hode X).2
  have hfirst (R : ℝ) (hR : 0 < R) :
      deriv u R = Ψ (coordinateInverse d ⟨R, hR⟩) ^ 2 :=
    (hasDerivAt_reduced_realization d Ψ hgauge u hu R hR).deriv
  have hsecond (R : ℝ) (hR : 0 < R) :
      deriv (deriv u) R =
        Ψ (coordinateInverse d ⟨R, hR⟩) * deriv Ψ (coordinateInverse d ⟨R, hR⟩) /
          (A (coordinateInverse d ⟨R, hR⟩) * deriv A (coordinateInverse d ⟨R, hR⟩)) :=
    (hasDerivAt_deriv_reduced_realization d Ψ hΨ hgauge u hu R hR).deriv
  have hAdleft := CHMOBVPEnergy.gauge_derivative_left_of_chmo_bvp κ (1 / Real.sqrt 2) Ψ A
    hκ hh hΨ hA hode hΨleft hΨright hAleft hAright
  have hleft : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := (hAdleft.comp (inverse_realization_tendsto_zero_right d v hv)).pow 2
    have heq : (fun R => deriv A (v R) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] u := by
      filter_upwards [self_mem_nhdsWithin] with R hR
      rw [hu R hR, hv R hR]
      rfl
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0)] using hlim.congr' heq
  have hright : Tendsto u atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlim := (hAright.comp (inverse_realization_tendsto_atTop d v hv)).pow 2
    have heq : (fun R => deriv A (v R) ^ 2) =ᶠ[atTop] u := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [hu R hR, hv R hR]
      rfl
    simpa only [Function.comp_def, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hlim.congr' heq
  refine ⟨u, contDiffOn_two_reduced_realization d Ψ hΨ hgauge u hu, ?_, ?_, ?_, ?_,
    hleft, hright, ?_⟩
  · intro R hR
    rw [hu R hR]
    exact sq_pos_of_pos (d.derivative_positive (coordinateInverse d ⟨R, hR⟩))
  · intro R hR
    rw [hfirst R hR]
    exact sq_pos_of_pos (hs (coordinateInverse d ⟨R, hR⟩)).1
  · intro R hR
    rw [hsecond R hR]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (hs _).1 (hs _).2.2.1)
      (mul_pos (hs _).2.2.2.1 (hs _).2.2.2.2.1)
  · intro R hR
    let X := coordinateInverse d ⟨R, hR⟩
    have huR : u R = deriv A X ^ 2 := hu R hR
    have hmap : A X ^ 2 = R := congrArg Subtype.val (coordinateMap_inverse d ⟨R, hR⟩)
    have he := CHMOBVPEnergy.energy_eq_half_of_chmo_bvp κ Ψ A hκ hΨ hA hode
      hΨleft hΨright hAleft hAright X
    unfold CHMOEnergy.energy at he
    have halg := reduced_equation_of_energy κ (Ψ X) (deriv Ψ X) (A X) (deriv A X)
      (ne_of_gt (hs X).2.2.2.1) (ne_of_gt (hs X).2.2.2.2.1) he
    rw [huR, hfirst R hR, hsecond R hR]
    rw [hmap] at halg
    exact halg
  · intro X
    have hR : 0 < A X ^ 2 := sq_pos_of_pos (hs X).2.2.2.1
    have hinv : coordinateInverse d ⟨A X ^ 2, hR⟩ = X := coordinateInverse_map d X
    have hvalue : u (A X ^ 2) = deriv A X ^ 2 := by
      rw [hu (A X ^ 2) hR]
      change deriv A (coordinateInverse d ⟨A X ^ 2, hR⟩) ^ 2 = _
      rw [hinv]
    refine ⟨hvalue, ?_, ?_⟩
    · rw [hfirst (A X ^ 2) hR, hinv]
    · rw [hsecond (A X ^ 2) hR, hinv]

end GiantVortex.CHMOReducedBVP

end
