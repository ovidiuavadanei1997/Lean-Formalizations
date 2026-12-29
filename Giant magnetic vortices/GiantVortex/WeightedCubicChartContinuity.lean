module

public import GiantVortex.ContractiveResidualContinuity
public import GiantVortex.ContractiveChartDerivative

/-! Joint continuity of fixed points and their linearized solutions follows
from the manuscript's weaker-norm residual comparison and exact cubic identity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

set_option backward.isDefEq.respectTransparency false in
theorem continuous_weighted_cubic_chart_and_derivative {A E F : Type*}
    [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] F) (hJn : ∀ z, ‖J z‖ ≤ ‖z‖) {r : ℝ} (hr : 0 < r)
    (C : A → ℝ) (hC : Continuous C) (v Z D : A → E)
    (hvc : Continuous (fun a => J (v a))) (hZn : ∀ a, ‖Z a‖ ≤ r/2)
    (Q : A → F → F) (hQ : ∀ a, ContDiff ℝ 1 (Q a))
    (hlip : ∀ a z u, ‖z‖ ≤ r → ‖u‖ ≤ r → ‖Q a z-Q a u‖ ≤ (1/3:ℝ)*‖z-u‖)
    (hfamily : ∀ M : ℝ, 0 ≤ M → ∀ w : A → E, (∀ a, ‖w a‖ ≤ M) →
      Continuous (fun a => J (w a)) → Continuous (fun a => Q a (J (w a))))
    (hcubic : ∀ a z u, HasDerivAt (fun t : ℝ => Q a (z+t • u))
      ((4/3:ℝ) • (Q a (z+(1/2:ℝ) • u)-Q a (z-(1/2:ℝ) • u))-
        (1/6:ℝ) • (Q a (z+u)-Q a (z-u))) 0)
    (hfix : ∀ a, C a • J (v a)+Q a (J (Z a)) = J (Z a))
    (hlinear : ∀ a, J (D a) = J (v a)+(fderiv ℝ (Q a) (J (Z a))) (J (D a))) :
    Continuous (fun a => J (Z a)) ∧ Continuous (fun a => J (D a)) := by
  have hZsmall : ∀ a, ‖J (Z a)‖ < r := fun a =>
    ((hJn (Z a)).trans (hZn a)).trans_lt (by linarith only [hr])
  have hZc : Continuous (fun a => J (Z a)) := by
    apply continuous_fixed_points_of_residual (fun a u => C a • J (v a)+Q a u) _ hfix
    · intro a b
      simpa only [add_sub_add_left_eq_sub] using
        hlip a (J (Z a)) (J (Z b)) (hZsmall a).le (hZsmall b).le
    · intro b
      exact ((hC.smul hvc).add
        (hfamily ‖Z b‖ (norm_nonneg _) (fun _ => Z b) (fun _ => le_rfl) continuous_const)).continuousAt
  have hAn : ∀ a, ‖fderiv ℝ (Q a) (J (Z a))‖ ≤ (1/3:ℝ) := by
    intro a
    have hder := ((hQ a).differentiable_one (J (Z a))).hasFDerivAt
    have hball : {u : F | ‖u‖ < r} ∈ 𝓝 (J (Z a)) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (hZsmall a)
    apply hder.le_of_lip' (by norm_num)
    filter_upwards [hball] with u hu
    exact hlip a u (J (Z a)) hu.le (hZsmall a).le
  refine ⟨hZc,?_⟩
  apply continuous_fixed_points_of_residual
    (fun a u => J (v a)+(fderiv ℝ (Q a) (J (Z a))) u) _ (fun a => (hlinear a).symm)
  · intro a b
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact ((fderiv ℝ (Q a) (J (Z a))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hAn a) (norm_nonneg _))
  · intro b
    have hshift : ∀ t : ℝ, Continuous (fun a => Q a (J (Z a)+t • J (D b))) := by
      intro t
      let M := r/2+|t| * ‖D b‖
      have hM : 0 ≤ M := add_nonneg (by linarith only [hr]) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      have hn : ∀ a, ‖Z a+t • D b‖ ≤ M := fun a =>
        (norm_add_le _ _).trans (add_le_add (hZn a) (norm_smul t (D b)).le)
      have hwc : Continuous (fun a => J (Z a+t • D b)) := by
        simp only [map_add,map_smul]
        exact
          (hZc.add (continuous_const : Continuous (fun _ : A => t • J (D b))))
      simpa only [map_add,map_smul] using
        hfamily M hM (fun a => Z a+t • D b) hn hwc
    have hp : Continuous (fun a => Q a (J (Z a)+(1/2:ℝ) • J (D b))) := hshift (1/2)
    have hm : Continuous (fun a => Q a (J (Z a)-(1/2:ℝ) • J (D b))) := by
      simpa only [neg_smul,sub_eq_add_neg] using hshift (-(1/2:ℝ))
    have hp1 : Continuous (fun a => Q a (J (Z a)+J (D b))) := by
      simpa only [one_smul] using hshift 1
    have hm1 : Continuous (fun a => Q a (J (Z a)-J (D b))) := by
      simpa only [neg_one_smul,sub_eq_add_neg] using hshift (-1)
    have heq : ∀ a, (fderiv ℝ (Q a) (J (Z a))) (J (D b)) =
        (4/3:ℝ) • (Q a (J (Z a)+(1/2:ℝ) • J (D b))-Q a (J (Z a)-(1/2:ℝ) • J (D b)))-
          (1/6:ℝ) • (Q a (J (Z a)+J (D b))-Q a (J (Z a)-J (D b))) := by
      intro a
      have hline : HasDerivAt (fun t : ℝ => J (Z a)+t • J (D b)) (J (D b)) 0 := by
        simpa only [one_smul,id_eq] using
          ((hasDerivAt_id (0:ℝ)).smul_const (J (D b))).const_add (J (Z a))
      have hbase : HasFDerivAt (Q a) (fderiv ℝ (Q a) (J (Z a)))
          (J (Z a)+(0:ℝ) • J (D b)) := by
        simpa only [zero_smul,add_zero] using
          ((hQ a).differentiable_one (J (Z a))).hasFDerivAt
      have hd := hbase.comp_hasDerivAt 0 hline
      simpa only [zero_smul,add_zero,Function.comp_def] using
        hd.unique (hcubic a (J (Z a)) (J (D b)))
    have hAc : Continuous (fun a => (fderiv ℝ (Q a) (J (Z a))) (J (D b))) :=
      (((hp.sub hm).const_smul (4/3:ℝ)).sub ((hp1.sub hm1).const_smul (1/6:ℝ))).congr
        (fun a => (heq a).symm)
    exact (hvc.add hAc).continuousAt

end GiantVortex.NonlinearLeft
end
