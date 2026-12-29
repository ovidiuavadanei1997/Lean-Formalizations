module

public import GiantVortex.CompleteSubsetContraction
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Banach's theorem for the literal sum of two component norms. -/

public section
open Set
namespace GiantVortex

theorem existsUnique_sum_ball_fixedPoint {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {r : ℝ} (hr : 0 ≤ r) (f : E × E → E × E)
    (hball : ∀ z, ‖z.1‖+‖z.2‖ ≤ r → ‖(f z).1‖+‖(f z).2‖ ≤ r)
    (hLip : ∀ z u, ‖z.1‖+‖z.2‖ ≤ r → ‖u.1‖+‖u.2‖ ≤ r →
      ‖(f z).1-(f u).1‖+‖(f z).2-(f u).2‖ ≤ (1/3:ℝ)*(‖z.1-u.1‖+‖z.2-u.2‖)) :
    ∃! z : E × E, ‖z.1‖+‖z.2‖ ≤ r ∧ f z = z := by
  let F : WithLp 1 (E × E) → WithLp 1 (E × E) := fun z => WithLp.toLp 1 (f z.ofLp)
  have hmap : MapsTo F {z | ‖z‖ ≤ r} {z | ‖z‖ ≤ r} := fun z hz =>
    (WithLp.prod_norm_eq_of_L1 (F z)).trans_le
      (hball z.ofLp ((WithLp.prod_norm_eq_of_L1 z).symm.trans_le hz))
  have hdist : ∀ z ∈ {z | ‖z‖ ≤ r}, ∀ u ∈ {z | ‖z‖ ≤ r},
      dist (F z) (F u) ≤ (1/3:ℝ)*dist z u := fun z hz u hu => by
    rw [WithLp.prod_dist_eq_of_L1, WithLp.prod_dist_eq_of_L1]
    simpa only [F, WithLp.fst, WithLp.snd, WithLp.ofLp_toLp, dist_eq_norm] using
      hLip z.ofLp u.ofLp ((WithLp.prod_norm_eq_of_L1 z).symm.trans_le hz)
        ((WithLp.prod_norm_eq_of_L1 u).symm.trans_le hu)
  obtain ⟨z, hz, huniq⟩ := existsUnique_fixedPoint_in_complete_set
    (s := {z : WithLp 1 (E×E) | ‖z‖ ≤ r})
    (isClosed_le continuous_norm continuous_const).isComplete
    ⟨0, (norm_zero : ‖(0:WithLp 1 (E×E))‖=0).trans_le hr⟩ F hmap hdist
  refine ⟨z.ofLp, ⟨(WithLp.prod_norm_eq_of_L1 z).symm.trans_le hz.1,
    congrArg WithLp.ofLp hz.2⟩, fun u hu => ?_⟩
  exact congrArg WithLp.ofLp (huniq (WithLp.toLp 1 u)
    ⟨(WithLp.prod_norm_eq_of_L1 (WithLp.toLp 1 u)).trans_le hu.1,
      congrArg (WithLp.toLp 1) hu.2⟩)

end GiantVortex
end
