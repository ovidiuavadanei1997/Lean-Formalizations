module

public import GiantVortex.RadialTrialAdmissible
public import GiantVortex.RadialScalarCapBound
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Positivity

/-! A capped minimizing sequence for the full radial tension. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialDirect

theorem energy_parts {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hβ : 0 < β) (hU : RadialAdmissible n β U) :
    let M := ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / (2 * r) * (deriv U.2 r)^2
    let D := ∫ r in Ioi (0 : ℝ), r * (deriv U.1 r)^2
    let C := ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / r * U.2 r^2 * U.1 r^2
    let P := ∫ r in Ioi (0 : ℝ), β / 2 * r * (1 - U.1 r^2)^2
    0 ≤ M ∧ 0 ≤ D ∧ 0 ≤ C ∧ 0 ≤ P ∧ radialEnergy n β U = M + D + C + P := by
  rcases hU with ⟨_, _, _, _, _, _, _, _, hM, hD, hC, hP⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact setIntegral_nonneg measurableSet_Ioi (fun r hr => by
      have : 0 < r := hr
      positivity)
  · exact setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (le_of_lt hr) (sq_nonneg _))
  · exact setIntegral_nonneg measurableSet_Ioi (fun r hr => by
      have : 0 < r := hr
      positivity)
  · exact setIntegral_nonneg measurableSet_Ioi (fun r hr => by
      have : 0 < r := hr
      positivity)
  · rw [radialEnergy, integral_add ((hM.fun_add hD).fun_add hC) hP,
      integral_add (hM.fun_add hD) hC, integral_add hM hD]

private theorem cap_comparison {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hβ : 0 < β) (hU : RadialAdmissible n β U) :
    radialEnergy n β (fun r => min (U.1 r) 1, U.2) ≤ radialEnergy n β U := by
  have hc := RadialCap.admissible_cap_scalar hβ.le hU
  apply integral_mono_ae (RadialVariation.admissible_energy_integrable hc)
    (RadialVariation.admissible_energy_integrable hU)
  filter_upwards [RadialCap.cap_deriv_le_ae_positive
    (fun a b ha hab => (hU.2.2.1 a b ha hab).1), ae_restrict_mem measurableSet_Ioi] with r hd hr
  exact add_le_add (add_le_add (add_le_add le_rfl (RadialCap.gradient_cap_le (le_of_lt hr) hd))
    (RadialCap.coupling_cap_le n (U.2 r) (U.1 r) (le_of_lt hr)))
      (RadialCap.potential_cap_le hβ.le (le_of_lt hr) (U.1 r))

theorem minimizing_sequence (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ m B : ℝ, ∃ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ),
      (∀ V, RadialAdmissible n β V → m ≤ radialEnergy n β V) ∧
      (∀ i, RadialAdmissible n β (U i)) ∧ (∀ i, (U i).1 1 ≤ 1) ∧
      (∀ i, radialEnergy n β (U i) ≤ B) ∧
      Tendsto (fun i => radialEnergy n β (U i)) atTop (𝓝 m) := by
  let S := {v : ℝ | ∃ V, RadialAdmissible n β V ∧ radialEnergy n β V = v}
  have hne : S.Nonempty := ⟨_, _, RadialTrial.admissible_trial n β zero_lt_one, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨hm, hd, hc, hp, he⟩ := energy_parts hβ hV
    exact (add_nonneg (add_nonneg (add_nonneg hm hd) hc) hp).trans_eq he.symm
  obtain ⟨v, hv, hl, hmem⟩ := exists_seq_tendsto_sInf hne hb
  choose V hV he using (show ∀ i, ∃ W, RadialAdmissible n β W ∧ radialEnergy n β W = v i from hmem)
  let U := fun i => (fun r => min ((V i).1 r) 1, (V i).2)
  have hlo : ∀ W, RadialAdmissible n β W → sInf S ≤ radialEnergy n β W :=
    fun W hW => csInf_le hb ⟨W, hW, rfl⟩
  have hU : ∀ i, RadialAdmissible n β (U i) :=
    fun i => RadialCap.admissible_cap_scalar hβ.le (hV i)
  have hi : ∀ i, radialEnergy n β (U i) ≤ v i :=
    fun i => (cap_comparison hβ (hV i)).trans_eq (he i)
  exact ⟨sInf S, v 0, U, hlo, hU, fun _ => min_le_right _ _,
    fun i => (hi i).trans (hv (Nat.zero_le i)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun i => hlo _ (hU i)) hi⟩

end GiantVortex.RadialDirect
end
