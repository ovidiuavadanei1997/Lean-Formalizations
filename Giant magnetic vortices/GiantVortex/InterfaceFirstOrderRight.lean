module

public import GiantVortex.InterfaceHalfheight
public import GiantVortex.InterfaceRightTailBounds
public import GiantVortex.InterfaceCompactFamilies
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open Set

namespace GiantVortex.InterfaceFirstOrderRight

/-- A common right exponential bound on values and first
derivatives in the original affine phase. C depends only on b and a. -/
theorem exists_uniform_first_order_right_bound {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, b ≤ (β : ℝ) →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β U → ∀ y ≥ 1,
        |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤
          C * Real.exp (-Real.sqrt (b / 8) * y) := by
  let q : ℝ := Real.sqrt (b / 8)
  let S : ℝ := 4 * (3 * a + 2) / Real.sqrt b
  let B : ℝ := 6 * a + 7
  let C : ℝ := (200000 + B) * Real.exp (q * S) + 1
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith only [hb])
  have hB : 0 < B := by dsimp only [B]; linarith only [ha]
  have hC : 0 < C := by dsimp only [C]; positivity
  have hfarC : 200000 * Real.exp (q * S) ≤ C := by
    have hp := mul_nonneg hB.le (Real.exp_pos (q * S)).le
    dsimp only [C]
    nlinarith only [hp]
  have hstripC : B * Real.exp (q * S) ≤ C := by
    have hp := (Real.exp_pos (q * S)).le
    dsimp only [C]
    nlinarith only [hp]
  refine ⟨C, hC, ?_⟩
  intro β hbβ U hU
  obtain ⟨V, _hV, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs
  have hΓ0 : U.2 0 ≤ 3 * a + 1 :=
    InterfaceAffinePhaseBounds.gauge_at_zero_le hb hbβ ha hba hU
  obtain ⟨s, hhalf, _hhalfUnique⟩ := InterfaceHalfheight.exists_unique_halfheight hU
  have hsS : s ≤ S := by
    have hloc := InterfaceHalfheight.halfheight_le_of_gauge_at_zero hb hbβ hU hhalf
    have hnum : 4 * (U.2 0 + 1) ≤ 4 * (3 * a + 2) := by
      linarith only [hΓ0]
    exact hloc.trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg b))
  have hΓanti : Antitone U.2 :=
    antitone_of_deriv_nonpos (hU.2.1.differentiable (by norm_num))
      (fun x => (hs x).2.2.2.2.2.1.le)
  have htail := InterfaceRightTailBounds.right_tail_bound_of_halfheight hb hbβ hU hhalf
  intro y hy
  change |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤
    C * Real.exp (-q * y)
  by_cases hsy : s ≤ y
  · have hm := mul_le_mul_of_nonneg_left hsS hq.le
    have he : Real.exp (-q * (y - s)) ≤
        Real.exp (q * S) * Real.exp (-q * y) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hm]
    calc
      |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤
          200000 * Real.exp (-q * (y - s)) := htail y hsy
      _ ≤ 200000 * (Real.exp (q * S) * Real.exp (-q * y)) :=
        mul_le_mul_of_nonneg_left he (by norm_num)
      _ = (200000 * Real.exp (q * S)) * Real.exp (-q * y) :=
        (mul_assoc _ _ _).symm
      _ ≤ C * Real.exp (-q * y) :=
        mul_le_mul_of_nonneg_right hfarC (Real.exp_pos _).le
  · have hyS : y ≤ S := (lt_of_not_ge hsy).le.trans hsS
    have hy0 : 0 ≤ y := by linarith only [hy]
    have hΓupper : U.2 y ≤ 3 * a + 1 := (hΓanti hy0).trans hΓ0
    have hΓabs : |U.2 y| ≤ 3 * a + 1 := by
      rw [abs_of_pos (hs y).2.2.2.1]
      exact hΓupper
    obtain ⟨_hΓglobal, hΦprime, hΓprime, _hΦsecond, _hΓsecond, _hstate⟩ :=
      InterfaceCompactFamilies.quantitative_bounds hb hbβ ha hba hU y
    have hΦprimeupper : |deriv U.1 y| ≤ 3 * a + 3 := by
      linarith only [hΦprime, hΓabs]
    have hdefect : |1 - U.1 y| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hs y).2.1.le)]
      linarith only [(hs y).1]
    have hsum : |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤ B := by
      dsimp only [B]
      linarith only [hdefect, hΓabs, hΦprimeupper, hΓprime]
    have he : 1 ≤ Real.exp (q * S) * Real.exp (-q * y) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hp := mul_nonneg hq.le (sub_nonneg.mpr hyS)
      nlinarith only [hp]
    calc
      |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤ B := hsum
      _ ≤ B * (Real.exp (q * S) * Real.exp (-q * y)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB.le
      _ = (B * Real.exp (q * S)) * Real.exp (-q * y) :=
        (mul_assoc _ _ _).symm
      _ ≤ C * Real.exp (-q * y) :=
        mul_le_mul_of_nonneg_right hstripC (Real.exp_pos _).le

end GiantVortex.InterfaceFirstOrderRight

end
