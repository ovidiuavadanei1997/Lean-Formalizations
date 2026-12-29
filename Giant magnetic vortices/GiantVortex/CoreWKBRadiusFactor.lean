module

public import GiantVortex.CoreWKBSquareRootJets
public import GiantVortex.CoreWKBPrefactorNumeric
public import GiantVortex.CoreWKBWindowWeights
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical-radius factor on the finite overlap window. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem radius_factor_window {L M R K : ℝ} {p : ℝ → ℝ}
    (hL : 1 ≤ L) (hLM : L < M) (hMR : 2 * M ≤ R) (hK : 0 ≤ K)
    (hρ : M ^ 3 / R ≤ 1 / L ^ 2)
    (hp : ∀ x ∈ Icc L M, 0 < p x ∧ x ≤ K * p x) :
    let f : ℝ → ℝ := fun x => Real.sqrt (R / (R - x))
    ContDiffOn ℝ 1 f (Icc L M) ∧
      (∀ x ∈ Icc L M, |f x| ≤ 3) ∧
      ∀ x ∈ Icc L M,
        |f x - 1| + |derivWithin f (Icc L M) x| / p x ≤ (2 + 3 * K) / L ^ 2 := by
  have hR : 0 < R := by linarith only [hL, hLM, hMR]
  have hr : ∀ x ∈ Icc L M, 0 < R - x := by
    intro x hx
    linarith only [hx.2, hMR, hL, hLM]
  have hc : ContDiffOn ℝ 1 (fun x => Real.sqrt (R / (R - x))) (Icc L M) :=
    (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun x hx => (hr x hx).ne')).sqrt
        (fun x hx => (div_pos hR (hr x hx)).ne')
  have hnum := fun x (hx : x ∈ Icc L M) => radius_prefactor_bounds
    (zero_lt_one.trans_le (hL.trans hx.1))
    (show 2 * x ≤ R by linarith only [hx.2, hMR]) (hp x hx).1 (hp x hx).2
  refine ⟨hc, fun x hx => (hnum x hx).1, ?_⟩
  intro x hx
  dsimp only
  rw [(radius_prefactor_hasDerivAt hR (by linarith only [hr x hx])).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hLM x hx)]
  have hw := window_radius_bounds hL hx.1 hx.2 hR
  calc
    _ ≤ 2 * x / R + 3 * K / (R * x) := add_le_add (hnum x hx).2.1 (hnum x hx).2.2
    _ = 2 * (x / R) + (3 * K) * (1 / (R * x)) := by ring
    _ ≤ 2 * (1 / L ^ 2) + (3 * K) * (1 / L ^ 2) := add_le_add
      (mul_le_mul_of_nonneg_left (hw.1.trans hρ) (by norm_num))
      (mul_le_mul_of_nonneg_left (hw.2.2.trans hρ) (by positivity))
    _ = (2 + 3 * K) / L ^ 2 := by ring

end GiantVortex.CoreWKB
end
