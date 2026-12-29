module

public import GiantVortex.RadialFrobeniusOrigin
import GiantVortex.ScalarConvexPositivity

/-! Propagating Frobenius positivity through an interval with nonnegative potential. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_positive_of_potential_nonneg (n : ℕ) (a b L : ℝ)
    (hV : ∀ u ∈ Ioc 0 L, 0 ≤ ((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) :
    ∀ u ∈ Ioc 0 L, 0 < branch n a b u ∧ 0 < deriv (branch n a b) u := by
  intro u hu
  have hsmall : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < u :=
    nhdsWithin_le_nhds (Iio_mem_nhds hu.1)
  have hzero : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨v, hv0, hvu, hv, hv'⟩ :=
    (hzero.and (hsmall.and (branch_eventually_pos n a b))).exists
  have hsub : Icc v u ⊆ Ioc 0 L := fun x hx => ⟨hv0.trans_le hx.1, hx.2.trans hu.2⟩
  apply ScalarConvexPositivity.positive_and_deriv_positive
    (a := v) (b := u) (f := branch n a b) ?_ ?_ ?_ hv hv' u ⟨hvu.le, le_rfl⟩
  · intro x hx
    exact (PowerSquaredComposition.hasDerivAt_value (hsub hx).1.ne'
      (regularFactor_hasDerivAt n a b (x ^ 2)).differentiableAt).differentiableAt
  · intro x hx
    exact (((branch_contDiffOn n a b).deriv_of_isOpen isOpen_Ioi (m := 1)
      (by exact le_top)).differentiableOn_one.differentiableAt
        (isOpen_Ioi.mem_nhds (hsub hx).1))
  · intro x hx hpos
    rw [branch_equation n a b x (hsub hx).1]
    exact mul_nonneg (hV x (hsub hx)) hpos.le

end GiantVortex.RadialFrobenius
end
