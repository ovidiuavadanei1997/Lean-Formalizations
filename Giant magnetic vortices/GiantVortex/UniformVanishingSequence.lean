module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! Choose one nonnegative vanishing tolerance from eventual fixed-tolerance bounds. -/

public section
open Filter Set
open scoped Topology
namespace GiantVortex.UniformVanishing

/-- A predicate increasing in its nonnegative tolerance admits one vanishing tolerance sequence
when every fixed positive tolerance works eventually. All data quantified inside `P` remain
uniform in the selected sequence. -/
theorem exists_nonneg_tendsto_zero_eventually (P : ℕ → ℝ → Prop)
    (hmono : ∀ n ε δ, 0 ≤ ε → ε ≤ δ → P n ε → P n δ)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, P n δ) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, P n (ε n) := by
  let b : ℕ → ℝ := fun n => sInf {δ : ℝ | 0 ≤ δ ∧ P n δ}
  have hb : ∀ n, 0 ≤ b n := fun n => Real.sInf_nonneg fun _ hδ => hδ.1
  have hb_le : ∀ n δ, 0 ≤ δ → P n δ → b n ≤ δ :=
    fun n δ hδ hP => csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hδ, hP⟩
  have ht : Tendsto b atTop (𝓝 0) := tendsto_order.2
    ⟨fun δ hδ => Eventually.of_forall fun n => hδ.trans_le (hb n),
      fun δ hδ => (hsmall (δ / 2) (half_pos hδ)).mono fun n hn =>
        (hb_le n (δ / 2) (half_pos hδ).le hn).trans_lt (half_lt_self hδ)⟩
  refine ⟨fun n => b n + 1 / ((n : ℝ) + 1),
    fun n => add_nonneg (hb n) (one_div_nonneg.mpr
      (add_nonneg (Nat.cast_nonneg n) zero_le_one)), ?_, ?_⟩
  · simpa only [add_zero] using ht.add tendsto_one_div_add_atTop_nhds_zero_nat
  · refine (hsmall 1 zero_lt_one).mono ?_
    intro n hn
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_of_csInf_lt
      (s := {δ : ℝ | 0 ≤ δ ∧ P n δ}) ⟨1, zero_le_one, hn⟩
      (lt_add_of_pos_right (b n) (one_div_pos.mpr
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))
    exact hmono n δ _ hδ.1 hlt.le hδ.2

end GiantVortex.UniformVanishing
end
