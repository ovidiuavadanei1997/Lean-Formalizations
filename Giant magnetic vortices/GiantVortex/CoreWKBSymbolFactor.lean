module

public import GiantVortex.CoreWKBSquareRootJets
public import GiantVortex.CoreWKBPrefactorNumeric
public import GiantVortex.CoreWKBNormalizedErrors
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The symbol-amplitude factor and its genuine weighted first derivative. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem symbol_factor_window {L M R K b : ℝ} {p : ℝ → ℝ}
    (hL : 1 ≤ L) (hLM : L < M) (hR : 0 < R) (hK : 0 ≤ K) (hb : 0 < b)
    (hρ : M ^ 3 / R ≤ 1 / L ^ 2) (hsmall : 2 * K ^ 2 / L ^ 2 ≤ 1)
    (hpc : ContDiffOn ℝ 1 p (Icc L M))
    (hp : ∀ x ∈ Icc L M, 0 < p x ∧ x ≤ K * p x)
    (hv : ∀ x ∈ Icc L M, |p x - b * x| ≤ K * (1 / x + x ^ 2 / R))
    (hd : ∀ x ∈ Icc L M, |derivWithin p (Icc L M) x| ≤ K) :
    let f : ℝ → ℝ := fun x => Real.sqrt (b * x / p x)
    ContDiffOn ℝ 1 f (Icc L M) ∧
      (∀ x ∈ Icc L M, |f x| ≤ 3) ∧
      ∀ x ∈ Icc L M,
        |f x - 1| + |derivWithin f (Icc L M) x| / p x ≤
          (2 * K ^ 2 + (3 / 2 : ℝ) * (K + K ^ 3)) / L ^ 2 := by
  have hx0 := fun x (hx : x ∈ Icc L M) => zero_lt_one.trans_le (hL.trans hx.1)
  have hc : ContDiffOn ℝ 1 (fun x => Real.sqrt (b * x / p x)) (Icc L M) :=
    ((contDiffOn_const.mul contDiffOn_id).div hpc (fun x hx => (hp x hx).1.ne')).sqrt
      (fun x hx => (div_pos (mul_pos hb (hx0 x hx)) (hp x hx).1).ne')
  have hval : ∀ x ∈ Icc L M, |Real.sqrt (b * x / p x) - 1| ≤ 2 * K ^ 2 / L ^ 2 := by
    intro x hx
    have hxpos := hx0 x hx
    have hn := (normalized_overlap_errors hK hL hx.1 hx.2 hR (hp x hx).1 (hp x hx).2
      (hv x hx) (show |(0 : ℝ)| ≤ K * (1 / x ^ 3 + x ^ 2 / R) by rw [abs_zero]; positivity)).1
    calc
      _ ≤ |p x - b * x| / p x := symbol_prefactor_value hb (hx0 x hx) (hp x hx).1
      _ ≤ K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) := hn
      _ ≤ K ^ 2 * (1 / L ^ 2 + 1 / L ^ 2) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hρ) (sq_nonneg K)
      _ = _ := by ring
  have hval3 : ∀ x ∈ Icc L M, |Real.sqrt (b * x / p x)| ≤ 3 := by
    intro x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [le_abs_self (Real.sqrt (b * x / p x) - 1), hval x hx, hsmall]
  refine ⟨hc, hval3, ?_⟩
  intro x hx
  dsimp only
  rw [(symbol_prefactor_hasDerivWithinAt hb (hx0 x hx) (hp x hx).1
    (hpc.differentiableOn (by norm_num) x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hLM x hx)]
  have hjet := symbol_prefactor_derivative hK (hx0 x hx) (hp x hx).1 (hp x hx).2
    (hd x hx) (hval3 x hx)
  have h2 := (window_inverse_bounds hL hx.1).1
  calc
    _ ≤ 2 * K ^ 2 / L ^ 2 + (3 / 2 : ℝ) * (K + K ^ 3) / x ^ 2 := add_le_add (hval x hx) hjet
    _ ≤ 2 * K ^ 2 / L ^ 2 + (3 / 2 : ℝ) * (K + K ^ 3) / L ^ 2 := by
      apply add_le_add le_rfl
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (3 / 2 : ℝ) * (K + K ^ 3))
    _ = _ := by ring

end GiantVortex.CoreWKB
end
