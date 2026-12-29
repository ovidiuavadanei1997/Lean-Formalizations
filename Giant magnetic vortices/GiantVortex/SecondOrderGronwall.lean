module

public import GiantVortex.LinearIVPPerturbation
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! General scalar second-order paths controlled by the Euler-independent Gronwall lemma. -/

public section
open Set
namespace GiantVortex.LinearIVP

theorem pair_le_exp_of_second_order_bound {f g h : ℝ → ℝ} {a b B K : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ t ∈ Ico a b, HasDerivAt f (g t) t)
    (hdg : ∀ t ∈ Ico a b, HasDerivAt g (h t) t)
    (hinit : max |f a| |g a| ≤ B) (hK : 1 ≤ K)
    (hbound : ∀ t ∈ Ico a b, |h t| ≤ K * max |f t| |g t|) :
    ∀ t ∈ Icc a b, max |f t| |g t| ≤ B * Real.exp (K * (t - a)) := by
  have hstate : ContinuousOn (fun t => (f t, g t)) (Icc a b) := hf.prodMk hg
  have hstate' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => (f s, g s)) (g t, h t) (Ici t) t :=
    fun t ht => ((hdf t ht).prodMk (hdg t ht)).hasDerivWithinAt
  have hi : ‖(f a, g a)‖ ≤ B := by simpa only [Prod.norm_mk, Real.norm_eq_abs] using hinit
  have hb : ∀ t ∈ Ico a b, ‖(g t, h t)‖ ≤ K * ‖(f t, g t)‖ + (0 : ℝ) := by
    intro t ht
    simp only [Prod.norm_mk, Real.norm_eq_abs, add_zero]
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        ((abs_nonneg (f t)).trans (le_max_left _ _)) hK)
    · exact hbound t ht
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hstate hstate' hi hb
  intro t ht
  simpa only [Prod.norm_mk, Real.norm_eq_abs, gronwallBound_ε0] using hgr t ht

end GiantVortex.LinearIVP
end
