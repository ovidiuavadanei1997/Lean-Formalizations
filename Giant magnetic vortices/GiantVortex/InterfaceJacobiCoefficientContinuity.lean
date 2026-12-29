module

public import GiantVortex.InterfaceJacobiCoefficients
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-window parameter continuity of the actual canonical Jacobi
coefficients. The source weighted continuity and each parameter's own
left affine baseline produce all background continuity used here. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceJacobiCoefficientContinuity

open InterfaceJacobiCoefficients

local notation "P" => Ioo (0 : ℝ) 4

private theorem orbit_solution (β : P) : InterfaceSolution β (interfaceOrbit β) :=
  ((interfaceOrbit_characterization β).1 _).mpr rfl

private theorem baseline_deriv (β : P) (y : ℝ) :
    deriv (fun t => (interfaceOrbit β).2 t + Real.sqrt (β : ℝ) * t) y =
      deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ) :=
  (((orbit_solution β).2.1.differentiable (by decide) y).hasDerivAt.fun_add
    (hasDerivAt_const_mul (Real.sqrt (β : ℝ)))).deriv

private theorem unweight {w A η : ℝ} (hw : 1 ≤ w) (hA : 0 ≤ A) (h : w * A < η) :
    A < η := by
  calc
    A = 1 * A := (one_mul A).symm
    _ ≤ w * A := mul_le_mul_of_nonneg_right hw hA
    _ < η := h

private theorem baseline_difference_bound (a b r s y : ℝ) :
    |a - b| ≤ |(a + r * y) - (b + s * y)| + |r - s| * |y| := by
  calc
    |a - b| = |((a + r * y) - (b + s * y)) - (r - s) * y| := congrArg abs (by ring)
    _ ≤ |(a + r * y) - (b + s * y)| + |(r - s) * y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((a + r * y) - (b + s * y)) 0 ((r - s) * y)
    _ = _ := by rw [abs_mul]

private theorem background_window
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ J, |(α : ℝ) - (β : ℝ)| < δ → ∀ y : ℝ, |y| ≤ T →
      |(interfaceOrbit α).1 y - (interfaceOrbit β).1 y| +
        |(interfaceOrbit α).2 y - (interfaceOrbit β).2 y| +
        |deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y| +
        |deriv (interfaceOrbit α).2 y - deriv (interfaceOrbit β).2 y| < ε := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, _, hcont⟩ := hN J hJ
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη4 : 4 * η = ε := by dsimp only [η]; ring
  have hc' : 0 < c / 2 := by linarith only [hc]
  have hcc' : c / 2 < c := by linarith only [hc]
  obtain ⟨δ₀, hδ₀, hδcont⟩ := hcont 1 (c / 2) hc' hcc' β hβ η hη
  have hTp : 0 < T + 1 := by linarith only [hT]
  have hsqcont : ContinuousAt Real.sqrt (β : ℝ) := Real.continuous_sqrt.continuousAt
  obtain ⟨δ₁, hδ₁, hδsqrt⟩ := Metric.continuousAt_iff.mp hsqcont
    (η / (T + 1)) (div_pos hη hTp)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro α hα hclose y hy
  have hclose₀ : |(α : ℝ) - (β : ℝ)| < δ₀ :=
    hclose.trans_le (min_le_left _ _)
  have hclose₁ : |(α : ℝ) - (β : ℝ)| < δ₁ :=
    hclose.trans_le (min_le_right _ _)
  have hsqrt : |Real.sqrt (α : ℝ) - Real.sqrt (β : ℝ)| < η / (T + 1) := by
    simpa only [Real.dist_eq] using hδsqrt (by simpa only [Real.dist_eq] using hclose₁)
  have hcontrol := hδcont α hα hclose₀
  by_cases hy₀ : y ≤ 0
  · have hw : 1 ≤ Real.exp (c / 2 * y ^ 2) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hc'.le (sq_nonneg y))
    have hl₀ := hcontrol.1 0 (by decide) y hy₀
    simp only [iteratedDeriv_zero] at hl₀
    have hl₀' := unweight hw (add_nonneg (abs_nonneg _) (abs_nonneg _)) hl₀
    have hl₁ := hcontrol.1 1 (by decide) y hy₀
    simp only [iteratedDeriv_one, baseline_deriv] at hl₁
    have hl₁' := unweight hw (add_nonneg (abs_nonneg _) (abs_nonneg _)) hl₁
    have hb₀ := baseline_difference_bound ((interfaceOrbit α).2 y) ((interfaceOrbit β).2 y)
      (Real.sqrt (α : ℝ)) (Real.sqrt (β : ℝ)) y
    have hb₁ := baseline_difference_bound (deriv (interfaceOrbit α).2 y)
      (deriv (interfaceOrbit β).2 y) (Real.sqrt (α : ℝ)) (Real.sqrt (β : ℝ)) 1
    simp only [mul_one, abs_one] at hb₁
    have hcor : |Real.sqrt (α : ℝ) - Real.sqrt (β : ℝ)| * (|y| + 1) < η := by
      calc
        _ ≤ |Real.sqrt (α : ℝ) - Real.sqrt (β : ℝ)| * (T + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hy]) (abs_nonneg _)
        _ < (η / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_right hsqrt hTp
        _ = η := div_mul_cancel₀ _ (ne_of_gt hTp)
    linarith only [hl₀', hl₁', hb₀, hb₁, hcor, hη4, hη]
  · have hyNonneg : 0 ≤ y := (lt_of_not_ge hy₀).le
    have hw : 1 ≤ Real.exp (c / 2 * y) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hc'.le hyNonneg)
    have hr₀ := hcontrol.2 0 (by decide) y hyNonneg
    simp only [iteratedDeriv_zero] at hr₀
    rw [show (1 - (interfaceOrbit α).1 y) - (1 - (interfaceOrbit β).1 y) =
      -((interfaceOrbit α).1 y - (interfaceOrbit β).1 y) by ring, abs_neg] at hr₀
    have hr₀' := unweight hw (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr₀
    have hr₁ := hcontrol.2 1 (by decide) y hyNonneg
    simp only [iteratedDeriv_one, deriv_const_sub] at hr₁
    rw [show (-deriv (interfaceOrbit α).1 y) - (-deriv (interfaceOrbit β).1 y) =
      -(deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y) by ring,
      abs_neg] at hr₁
    have hr₁' := unweight hw (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr₁
    linarith only [hr₀', hr₁', hη4, hη]

private noncomputable def background (β : P) : Fin 4 → C(ℝ, ℝ) :=
  ![⟨(interfaceOrbit β).1, (orbit_solution β).1.continuous⟩,
    ⟨(interfaceOrbit β).2, (orbit_solution β).2.1.continuous⟩,
    ⟨deriv (interfaceOrbit β).1, (orbit_solution β).1.differentiable_deriv_two.continuous⟩,
    ⟨deriv (interfaceOrbit β).2, (orbit_solution β).2.1.differentiable_deriv_two.continuous⟩]

set_option backward.isDefEq.respectTransparency false in
private theorem scalar_map_continuous
    (J : Set P) (F : P → C(ℝ, ℝ))
    (hF : ∀ β ∈ J, ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ J, |(α : ℝ) - (β : ℝ)| < δ →
        ∀ y : ℝ, |y| ≤ T → |F α y - F β y| < ε) :
    Continuous (fun β : J => F (β : P)) := by
  apply continuous_iff_continuousAt.mpr
  intro β
  change Tendsto (fun α : J => F (α : P)) (𝓝 β) (𝓝 (F (β : P)))
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun y : ℝ => y) K)
  let T : ℝ := max 0 R
  have hT : 0 ≤ T := le_max_left _ _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hF (β : P) β.property T hT ε hε
  filter_upwards [Metric.ball_mem_nhds β hδ] with α hα
  intro y hy
  have hdist : |((α : P) : ℝ) - ((β : P) : ℝ)| < δ := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hα
  have hyT : |y| ≤ T := by
    have h := (hR y hy).trans (le_max_right 0 R)
    simpa only [id_eq, Real.norm_eq_abs] using h
  rw [dist_comm]
  simpa only [Real.dist_eq] using hbound (α : P) α.property hdist y hyT

private theorem background_continuous (J : Set P) (hJ : IsCompact (closure J))
    (j : Fin 4) : Continuous (fun β : J => background (β : P) j) := by
  apply scalar_map_continuous J (fun β => background β j)
  intro β hβ T hT ε hε
  obtain ⟨δ, hδ, hbound⟩ := background_window J hJ β hβ T hT ε hε
  refine ⟨δ, hδ, ?_⟩
  intro α hα hdist y hy
  have h := hbound α hα hdist y hy
  fin_cases j
  · change |(interfaceOrbit α).1 y - (interfaceOrbit β).1 y| < ε
    linarith only [h, abs_nonneg ((interfaceOrbit α).2 y - (interfaceOrbit β).2 y),
      abs_nonneg (deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit α).2 y - deriv (interfaceOrbit β).2 y)]
  · change |(interfaceOrbit α).2 y - (interfaceOrbit β).2 y| < ε
    linarith only [h, abs_nonneg ((interfaceOrbit α).1 y - (interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit α).2 y - deriv (interfaceOrbit β).2 y)]
  · change |deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y| < ε
    linarith only [h, abs_nonneg ((interfaceOrbit α).1 y - (interfaceOrbit β).1 y),
      abs_nonneg ((interfaceOrbit α).2 y - (interfaceOrbit β).2 y),
      abs_nonneg (deriv (interfaceOrbit α).2 y - deriv (interfaceOrbit β).2 y)]
  · change |deriv (interfaceOrbit α).2 y - deriv (interfaceOrbit β).2 y| < ε
    linarith only [h, abs_nonneg ((interfaceOrbit α).1 y - (interfaceOrbit β).1 y),
      abs_nonneg ((interfaceOrbit α).2 y - (interfaceOrbit β).2 y),
      abs_nonneg (deriv (interfaceOrbit α).1 y - deriv (interfaceOrbit β).1 y)]

private theorem joint_continuous (J : Set P) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => q11 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q12 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q21 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q22 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q11 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q12 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q21 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q22 (z.1 : P)) z.2) := by
  have hP : Continuous (fun z : J × ℝ => (interfaceOrbit (z.1 : P)).1 z.2) :=
    continuous_eval.comp (((background_continuous J hJ 0).comp continuous_fst).prodMk continuous_snd)
  have hG : Continuous (fun z : J × ℝ => (interfaceOrbit (z.1 : P)).2 z.2) :=
    continuous_eval.comp (((background_continuous J hJ 1).comp continuous_fst).prodMk continuous_snd)
  have hV : Continuous (fun z : J × ℝ => deriv (interfaceOrbit (z.1 : P)).1 z.2) :=
    continuous_eval.comp (((background_continuous J hJ 2).comp continuous_fst).prodMk continuous_snd)
  have hW : Continuous (fun z : J × ℝ => deriv (interfaceOrbit (z.1 : P)).2 z.2) :=
    continuous_eval.comp (((background_continuous J hJ 3).comp continuous_fst).prodMk continuous_snd)
  have hβ : Continuous (fun z : J × ℝ => ((z.1 : P) : ℝ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hG.pow 2).add ((continuous_const.mul hβ).mul ((hP.pow 2).sub continuous_const))
  · exact (continuous_const.mul hG).mul hP
  · exact (continuous_const.mul hG).mul hP
  · exact continuous_const.mul ((hP.pow 2).sub continuous_const)
  · have heq : (fun z : J × ℝ => deriv (q11 (z.1 : P)) z.2) =
        fun z => 2 * (interfaceOrbit (z.1 : P)).2 z.2 * deriv (interfaceOrbit (z.1 : P)).2 z.2 +
          6 * ((z.1 : P) : ℝ) * (interfaceOrbit (z.1 : P)).1 z.2 *
            deriv (interfaceOrbit (z.1 : P)).1 z.2 :=
      funext fun z => (deriv_coefficients (z.1 : P) z.2).1
    rw [heq]
    exact ((continuous_const.mul hG).mul hW).add
      (((continuous_const.mul hβ).mul hP).mul hV)
  · have heq : (fun z : J × ℝ => deriv (q12 (z.1 : P)) z.2) =
        fun z => 2 * deriv (interfaceOrbit (z.1 : P)).2 z.2 * (interfaceOrbit (z.1 : P)).1 z.2 +
          2 * (interfaceOrbit (z.1 : P)).2 z.2 * deriv (interfaceOrbit (z.1 : P)).1 z.2 :=
      funext fun z => (deriv_coefficients (z.1 : P) z.2).2.1
    rw [heq]
    exact ((continuous_const.mul hW).mul hP).add ((continuous_const.mul hG).mul hV)
  · have heq : (fun z : J × ℝ => deriv (q21 (z.1 : P)) z.2) =
        fun z => 4 * deriv (interfaceOrbit (z.1 : P)).2 z.2 * (interfaceOrbit (z.1 : P)).1 z.2 +
          4 * (interfaceOrbit (z.1 : P)).2 z.2 * deriv (interfaceOrbit (z.1 : P)).1 z.2 :=
      funext fun z => (deriv_coefficients (z.1 : P) z.2).2.2.1
    rw [heq]
    exact ((continuous_const.mul hW).mul hP).add ((continuous_const.mul hG).mul hV)
  · have heq : (fun z : J × ℝ => deriv (q22 (z.1 : P)) z.2) =
        fun z => 4 * (interfaceOrbit (z.1 : P)).1 z.2 * deriv (interfaceOrbit (z.1 : P)).1 z.2 :=
      funext fun z => (deriv_coefficients (z.1 : P) z.2).2.2.2
    rw [heq]
    exact (continuous_const.mul hP).mul hV

theorem coefficients_joint_continuous (J : Set P) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => q11 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q12 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q21 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => q22 (z.1 : P) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q11 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q12 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q21 (z.1 : P)) z.2) ∧
    Continuous (fun z : J × ℝ => deriv (q22 (z.1 : P)) z.2) := by
  exact joint_continuous J hJ

private noncomputable def error (α β : P) (y : ℝ) : ℝ :=
  |q11 α y - q11 β y| + |q12 α y - q12 β y| + |q21 α y - q21 β y| +
    |q22 α y - q22 β y| + |deriv (q11 α) y - deriv (q11 β) y| +
    |deriv (q12 α) y - deriv (q12 β) y| + |deriv (q21 α) y - deriv (q21 β) y| +
    |deriv (q22 α) y - deriv (q22 β) y|

private theorem error_self (β : P) (y : ℝ) : error β β y = 0 := by
  simp only [error, sub_self, abs_zero, zero_add]

private theorem error_continuous (J : Set P) (hJ : IsCompact (closure J)) (β : P) :
    Continuous (fun z : J × ℝ => error (z.1 : P) β z.2) := by
  obtain ⟨h11, h12, h21, h22, hd11, hd12, hd21, hd22⟩ := joint_continuous J hJ
  obtain ⟨hc11, hc12, hc21, hc22⟩ := coefficients_contDiff β
  exact (((((((h11.sub (hc11.continuous.comp continuous_snd)).abs.add
    (h12.sub (hc12.continuous.comp continuous_snd)).abs).add
    (h21.sub (hc21.continuous.comp continuous_snd)).abs).add
    (h22.sub (hc22.continuous.comp continuous_snd)).abs).add
    (hd11.sub (hc11.differentiable_deriv_two.continuous.comp continuous_snd)).abs).add
    (hd12.sub (hc12.differentiable_deriv_two.continuous.comp continuous_snd)).abs).add
    (hd21.sub (hc21.differentiable_deriv_two.continuous.comp continuous_snd)).abs).add
    (hd22.sub (hc22.differentiable_deriv_two.continuous.comp continuous_snd)).abs

theorem coefficients_parameter_continuous_on_windows
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (T ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ J, |(α : ℝ) - (β : ℝ)| < δ →
      ∀ y ∈ Icc (-T) T,
        |q11 α y - q11 β y| + |q12 α y - q12 β y| + |q21 α y - q21 β y| +
          |q22 α y - q22 β y| + |deriv (q11 α) y - deriv (q11 β) y| +
          |deriv (q12 α) y - deriv (q12 β) y| + |deriv (q21 α) y - deriv (q21 β) y| +
          |deriv (q22 α) y - deriv (q22 β) y| < ε := by
  let βJ : J := ⟨β, hβ⟩
  obtain ⟨V, hV, hcontrol⟩ := (isCompact_Icc : IsCompact (Icc (-T) T)).mem_uniformity_of_prod
    (f := fun α : J => fun y : ℝ => error (α : P) β y) (s := univ) (q := βJ)
    (error_continuous J hJ β).continuousOn (mem_univ _) (Metric.dist_mem_uniformity hε)
  have hV' : V ∈ 𝓝 βJ := by simpa only [nhdsWithin_univ] using hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV'
  refine ⟨δ, hδ, ?_⟩
  intro α hα hclose y hy
  let αJ : J := ⟨α, hα⟩
  have hαnear : αJ ∈ Metric.ball βJ δ := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hclose
  have hpoint : dist (error α β y) (error β β y) < ε :=
    hcontrol αJ (hball hαnear) y hy
  have habs : |error α β y| < ε := by
    simpa only [error_self, Real.dist_eq, sub_zero] using hpoint
  exact (le_abs_self _).trans_lt habs

end GiantVortex.InterfaceJacobiCoefficientContinuity

end
