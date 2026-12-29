module

public import GiantVortex.ReflectedFrobeniusConstruction
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp

/-! The first jet and logarithmic slope are determined by the intrinsic normalized value. -/

public section
open Set
namespace GiantVortex.RadialFrobenius

theorem normalized_jet_of_value_eq (n : ℕ) (a b K R : ℝ)
    (D E : C(Ico K R, ℝ)) (F : ℝ → ℝ)
    (hrep : ∀ x : Ico K R, F x = D x)
    (hjet : ∀ x : Ico K R, HasDerivWithinAt F (E x) (Ico K R) (x : ℝ))
    (hvalue : ∀ x : Ico K R, D x = normalizedValueMap n a b K R x) :
    ∀ x : Ico K R, E x = normalizedJetMap n a b K R x := by
  intro x
  have heq : ∀ y ∈ Ico K R,
      branch n a b (R - y) / branch n a b (R - K) = F y := by
    intro y hy
    exact ((hrep ⟨y, hy⟩).trans (hvalue ⟨y, hy⟩)).symm
  have hd := (hjet x).congr_of_mem heq x.property
  have huniq := uniqueDiffOn_Ico K R x x.property
  exact (hd.derivWithin huniq).symm.trans ((normalized_maps_jets n a b K R x).1.derivWithin huniq)

theorem normalized_log_slope (n : ℕ) (a b K R : ℝ) (x : Ico K R)
    (hL : branch n a b (R - K) ≠ 0) :
    -normalizedJetMap n a b K R x / normalizedValueMap n a b K R x =
      deriv (branch n a b) (R - x) / branch n a b (R - x) := by
  change -(-deriv (branch n a b) (R - x) / branch n a b (R - K)) /
    (branch n a b (R - x) / branch n a b (R - K)) = _
  simp only [neg_div, neg_neg]
  exact div_div_div_cancel_right₀ hL _ _

end GiantVortex.RadialFrobenius
end
