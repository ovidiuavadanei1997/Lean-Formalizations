module

public import GiantVortex.WithinJetRestriction
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The moving terminal window does not alter the defect on a fixed
nondegenerate subwindow once both actual within jets are restricted. -/

public section
open Set Filter
namespace GiantVortex.WeberSymbolConvergence

theorem moving_defect_of_fixed {ι : Type*} {l : Filter ι} {L M : ℝ}
    {p Φ : ι → ℝ → ℝ} {β T : ι → ℝ} {E : ℝ → ℝ} (hLM : L < M)
    (hreg : ∀ᶠ j in l, M ≤ T j ∧ ContDiffOn ℝ 2 (p j) (Icc L (T j)))
    (hlim : TendstoUniformlyOn
      (fun j η => β j * Φ j η ^ 2 -
        (3 / 4 : ℝ) * (derivWithin (p j) (Icc L M) η) ^ 2 / (p j η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L M)) (Icc L M) η / p j η)
      E l (Icc L M)) :
    TendstoUniformlyOn
      (fun j η => β j * Φ j η ^ 2 -
        (3 / 4 : ℝ) * (derivWithin (p j) (Icc L (T j)) η) ^ 2 / (p j η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L (T j))) (Icc L (T j)) η / p j η)
      E l (Icc L M) := by
  apply hlim.congr
  filter_upwards [hreg] with j hj
  intro η hη
  have he := WithinJetRestriction.first_second_jets_restrict
    (Icc_subset_Icc le_rfl hj.1) (uniqueDiffOn_Icc hLM)
    (uniqueDiffOn_Icc (hLM.trans_le hj.1)) hj.2 hη
  dsimp only
  rw [he.1, he.2]

end GiantVortex.WeberSymbolConvergence
end
