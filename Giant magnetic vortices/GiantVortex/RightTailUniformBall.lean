module

public import GiantVortex.RightTailBall
import GiantVortex.RightTailNonlinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the radius before choosing the cutoff. The optional lower bound
D leaves room for a prescribed uniform bound on the physical tails. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

theorem disk_amplitude_bound {M : ℝ} {a z : ℝ × ℝ}
    (ha : |a.1| + |a.2| ≤ M) (hz : z ∈ disk) :
    |(a+z).1| + |(a+z).2| ≤ M + 2 := by
  change z.1 ^ 2 + z.2 ^ 2 < 1 at hz
  have hx : |z.1| ≤ 1 := abs_le.mpr (by
    constructor <;> nlinarith only [hz, sq_nonneg z.2, sq_nonneg (z.1-1), sq_nonneg (z.1+1)])
  have hy : |z.2| ≤ 1 := abs_le.mpr (by
    constructor <;> nlinarith only [hz, sq_nonneg z.1, sq_nonneg (z.2-1), sq_nonneg (z.2+1)])
  exact (add_le_add (abs_add_le a.1 z.1) (abs_add_le a.2 z.2)).trans
    (by linarith only [ha,hx,hy])

theorem uniform_ball (ρ M D : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
      let κ := A * Real.exp (-(3*ρ) * (K : ℝ))
      κ ≤ 1/3 ∧ ∀ (β : Ioo (0 : ℝ) 4) (r : Option ℝ),
        4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
        large r (Real.sqrt 2) → large r (Real.sqrt (2 * (β : ℝ))) →
        ∀ a : ℝ × ℝ, |a.1| + |a.2| ≤ M → family β K r a b κ := by
  obtain ⟨C, hC, hmap⟩ := exists_uniform_maps ρ hρ
  let b := 3 * C * (M+2) + 1 + |D|
  have hb : 0 < b := by unfold b; positivity
  have hD : D < b := by
    have hc : 0 < 3 * C * (M+2) := by positivity
    unfold b
    linarith only [hc, le_abs_self D]
  let A := C * (34 * b + 21 * b ^ 2)
  have hA : 0 < A := by unfold A; positivity
  have hd : Tendsto (fun t : ℝ => Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have ht : Tendsto (fun t : ℝ => A * Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul A
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))
  refine ⟨b, hb, hD, A, hA, max 1 L, le_max_left _ _, ?_⟩
  intro K hK κ
  have hs : κ ≤ 1/3 := (hL K ((le_max_right _ _).trans hK)).le
  refine ⟨hs, ?_⟩
  intro β r hg hm hμ a ha
  obtain ⟨P, hP, hV, h₀, hl⟩ := hmap β K r ((le_max_left _ _).trans hK) hg hm hμ a
  refine family_of_bounds hb (mul_nonneg hA.le (Real.exp_pos _).le) hs hP hV
    (fun z hz => (h₀ z).trans ?_) (fun z _ => hl z b hb.le)
  exact (mul_le_mul_of_nonneg_left (disk_amplitude_bound ha hz) hC.le).trans
    (by unfold b; linarith only [abs_nonneg D])

end GiantVortex.RightTail
end
