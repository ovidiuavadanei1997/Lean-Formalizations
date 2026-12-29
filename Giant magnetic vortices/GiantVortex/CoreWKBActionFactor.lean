module

public import GiantVortex.CoreWKBActionJets
public import GiantVortex.CoreWKBActionError
public import GiantVortex.CoreWKBErrorNumeric
public import GiantVortex.CoreWKBNormalizedErrors
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponentiating the integrated symbol error with its genuine derivative. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem action_factor_window {L M R K b β : ℝ} {p : ℝ → ℝ}
    (hL : 1 ≤ L) (hLM : L < M) (hR : 0 < R) (hK : 1 ≤ K) (hb : 0 < b)
    (hρ : M ^ 3 / R ≤ 1 / L ^ 2) (hsmall : 2 * K ^ 2 / L ^ 2 ≤ 1)
    (hpc : ContDiffOn ℝ 1 p (Icc L M))
    (hp : ∀ x ∈ Icc L M, 0 < p x ∧ x ≤ K * p x)
    (he : ∀ x ∈ Icc L M, |p x - (b * x - β / (2 * b * x))| ≤
      K * (1 / x ^ 3 + x ^ 2 / R)) :
    let E : ℝ → ℝ := fun x => FiniteWeber.action p L x -
      (b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L))
    let f : ℝ → ℝ := fun x => Real.exp (-E x)
    ContDiffOn ℝ 1 f (Icc L M) ∧
      (∀ x ∈ Icc L M, |f x| ≤ 3) ∧
      ∀ x ∈ Icc L M,
        |f x - 1| + |derivWithin f (Icc L M) x| / p x ≤ 6 * (K + K ^ 2) / L ^ 2 := by
  let E : ℝ → ℝ := fun x => FiniteWeber.action p L x -
    (b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L))
  have hL0 := zero_lt_one.trans_le hL
  have hK0 := zero_le_one.trans hK
  have hEc : ContDiffOn ℝ 1 E (Icc L M) := action_correction_contDiffOn hL0 hLM hpc
  have hEvalue : ∀ x ∈ Icc L M, |E x| ≤ 2 * K / L ^ 2 := by
    intro x hx
    have hv := action_error_bound hL0 hx.1 hK0 hR hb
      (hpc.continuousOn.mono (Icc_subset_Icc le_rfl hx.2))
      (fun s hs => he s ⟨hs.1, hs.2.trans hx.2⟩)
    rw [Real.log_div (hL0.trans_le hx.1).ne' hL0.ne'] at hv
    calc
      |E x| ≤ K / L ^ 2 + K * x ^ 3 / R := hv
      _ = K / L ^ 2 + K * (x ^ 3 / R) := by ring
      _ ≤ K / L ^ 2 + K * (1 / L ^ 2) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((window_radius_bounds hL hx.1 hx.2 hR).2.1.trans hρ) hK0)
      _ = _ := by ring
  have hEsmall : ∀ x ∈ Icc L M, |E x| ≤ 1 := by
    intro x hx
    apply (hEvalue x hx).trans
    apply le_trans _ hsmall
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    nlinarith only [hK, mul_nonneg (sub_nonneg.mpr hK) hK0]
  have hEjet : ∀ x ∈ Icc L M,
      |E x| + |p x - (b * x - β / (2 * b * x))| / p x ≤ 2 * (K + K ^ 2) / L ^ 2 := by
    intro x hx
    have hxpos := hL0.trans_le hx.1
    have hn := (normalized_overlap_errors hK0 hL hx.1 hx.2 hR (hp x hx).1 (hp x hx).2
      (show |(0 : ℝ)| ≤ K * (1 / x + x ^ 2 / R) by rw [abs_zero]; positivity)
      (he x hx)).2
    calc
      _ ≤ 2 * K / L ^ 2 + K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) := add_le_add (hEvalue x hx) hn
      _ ≤ 2 * K / L ^ 2 + K ^ 2 * (1 / L ^ 2 + 1 / L ^ 2) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρ) (sq_nonneg K))
      _ = _ := by ring
  have hnum := fun x (hx : x ∈ Icc L M) => exponential_jet_bound (hp x hx).1 (hEsmall x hx) (hEjet x hx)
  refine ⟨hEc.neg.exp, fun x hx => (hnum x hx).1, ?_⟩
  intro x hx
  have hj := (action_correction_hasDerivWithinAt (β := β) hL0 hb hpc.continuousOn hx).neg.exp
  simp only [Pi.neg_apply] at hj
  dsimp only
  rw [hj.derivWithin (uniqueDiffOn_Icc hLM x hx)]
  change |Real.exp (-E x) - 1| +
    |Real.exp (-E x) * (-(p x - (b * x - β / (2 * b * x))))| / p x ≤ _
  rw [mul_comm (Real.exp (-E x))]
  convert (hnum x hx).2 using 1
  ring

end GiantVortex.CoreWKB
end
