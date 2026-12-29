module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary generic compact-parameter witness construction.
Compact closure is taken inside the valid subtype, so positivity is uniform.
The compact lower-bound theorem handles the empty set too: no default min,
nonemptiness premise or endpoints are introduced. -/

public section

open Set

namespace GiantVortex.InterfaceParameterWindow

/-- One positive lower parameter and one finite common cutoff work for all
parameters in the compact subtype closure, including when J is empty. -/
theorem exists_common_bounds (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ b a : ℝ, 0 < b ∧ 2 ≤ a ∧ 16 ≤ b * a ^ 2 ∧
      ∀ β ∈ closure J, b ≤ (β : ℝ) := by
  obtain ⟨b, hb, hbound⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) (closure J))
    (fun β _ => β.property.1)
  let a : ℝ := 4 + 4 / b
  have ha4 : 4 ≤ a := by
    dsimp only [a]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) hb.le)
  have hba_eq : b * a = 4 * b + 4 := by
    dsimp only [a]
    field_simp [ne_of_gt hb]
  have hba4 : 4 ≤ b * a := by rw [hba_eq]; linarith only [hb]
  have hba16 : 16 ≤ b * a ^ 2 := by
    calc
      16 = (4 : ℝ) * 4 := by norm_num
      _ ≤ (b * a) * a := mul_le_mul hba4 ha4 (by norm_num)
        (by linarith only [hba4])
      _ = b * a ^ 2 := by ring
  exact ⟨b, a, hb, (by linarith only [ha4]), hba16, hbound⟩

end GiantVortex.InterfaceParameterWindow

end
