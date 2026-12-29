module

public import GiantVortex.UniformTaylorTube
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A uniform first-order remainder from joint continuity of the actual
within derivative on a compact tube of variable closed intervals. -/

public section
open Set
namespace GiantVortex.UniformTaylor

theorem uniform_first_order_remainder {A E : Type*}
    [MetricSpace A] [CompactSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a r : A → ℝ) (ha : Continuous a) (hr : Continuous r) (hpos : ∀ b, 0 < r b)
    (F dF : A → ℝ → E)
    (hderiv : ∀ b, ∀ x ∈ Icc (a b-r b) (a b+r b),
      HasDerivWithinAt (F b) (dF b x) (Icc (a b-r b) (a b+r b)) x)
    (hjoint : ContinuousOn (fun z : A × ℝ => dF z.1 z.2)
      {z : A × ℝ | z.2 ∈ Icc (a z.1-r z.1) (a z.1+r z.1)}) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b : A, ∀ x : ℝ,
      x ∈ Icc (a b-r b) (a b+r b) → |x-a b| < δ →
      ‖F b x-F b (a b)-(x-a b) • dF b (a b)‖ ≤ ε*|x-a b| := by
  intro ε hε
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_variable_interval a r ha hr hpos).uniformContinuousOn_of_continuous hjoint) ε hε
  refine ⟨δ,hδ,?_⟩
  intro b x hx hdist
  let s := Icc (a b-r b) (a b+r b) ∩ Metric.ball (a b) δ
  have hcenter : a b ∈ Icc (a b-r b) (a b+r b) :=
    ⟨sub_le_self _ (hpos b).le,le_add_of_nonneg_right (hpos b).le⟩
  have hcs : a b ∈ s := ⟨hcenter,by simpa only [Metric.mem_ball,dist_self] using hδ⟩
  have hxs : x ∈ s := ⟨hx,by simpa only [Metric.mem_ball,Real.dist_eq] using hdist⟩
  have hd : ∀ t ∈ s, HasDerivWithinAt
      (fun y => F b y-(y-a b) • dF b (a b)) (dF b t-dF b (a b)) s t := by
    intro t ht
    simpa only [one_smul,id_eq] using ((hderiv b t ht.1).mono inter_subset_left).fun_sub
      (((hasDerivAt_id t).sub_const (a b)).hasDerivWithinAt.smul_const (dF b (a b)))
  have hbound : ∀ t ∈ s, ‖dF b t-dF b (a b)‖ ≤ ε := by
    intro t ht
    have hclose : dist (b,t) (b,a b) < δ := by
      simpa only [dist_prod_same_left,Metric.mem_ball] using ht.2
    simpa only [dist_eq_norm] using (huniform (b,t) ht.1 (b,a b) hcenter hclose).le
  simpa only [sub_self,zero_smul,sub_zero,Real.norm_eq_abs,sub_right_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
      ((convex_Icc _ _).inter (convex_ball (a b) δ)) hcs hxs

end GiantVortex.UniformTaylor
end
