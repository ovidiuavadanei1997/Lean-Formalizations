module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! First-crossing positivity from an open endpoint, with no global sign premise. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarFirstCrossing

theorem nonneg_of_positive_derivative_at_zeros {f fp : ℝ → ℝ} {L : ℝ}
    (hd : ∀ u ∈ Ioc 0 L, HasDerivAt f (fp u) u)
    (hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u)
    (hz : ∀ u ∈ Ioc 0 L, f u = 0 → 0 < fp u) :
    ∀ u ∈ Ioc 0 L, 0 ≤ f u := by
  intro u hu
  obtain ⟨a, hfa, ha⟩ := (hpos.and (Ioo_mem_nhdsGT hu.1)).exists
  have hsub : Icc a u ⊆ Ioc 0 L := fun x hx =>
    ⟨ha.1.trans_le hx.1, hx.2.trans hu.2⟩
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun x => -f x) (f' := fun x => -fp x) (B := fun _ => (0 : ℝ))
    (B' := fun _ => (0 : ℝ))
    (fun x hx => (hd x (hsub hx)).neg.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hsub ⟨hx.1, hx.2.le⟩)).neg.hasDerivWithinAt)
    (by linarith only [hfa]) (fun x => hasDerivAt_const x 0)
    (fun x hx hx0 => by
      have hf0 : f x = 0 := neg_eq_zero.mp hx0
      exact neg_neg_of_pos (hz x (hsub ⟨hx.1, hx.2.le⟩) hf0))
    (x := u) ⟨ha.2.le, le_rfl⟩
  exact neg_nonpos.mp h

end GiantVortex.ScalarFirstCrossing
end
