module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.CHMOIVP
public import GiantVortex.RealCurveCompactness
import GiantVortex.InterfaceCauchyBounds
import GiantVortex.MidpointClassification
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness in the half-height normalization. A uniform bound at the
midpoint and the inherited slope control give finite-window bounds for
the state, then compactness of the polynomial field controls its derivative. -/

public section

open Set Filter Topology
open scoped Topology

namespace GiantVortex.Midpoint

theorem state_deriv (β : Ioo (0 : ℝ) 4) (m x : ℝ) :
    let W := fun t => CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 (t + m)
    HasDerivAt W ![W x 1, (W x 2) ^ 2 * W x 0 + (β : ℝ) * W x 0 * ((W x 0) ^ 2 - 1),
      W x 3, 2 * W x 2 * (W x 0) ^ 2] x := by
  have h : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  apply HasDerivAt.comp_add_const
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h.1.differentiable (by norm_num) _).hasDerivAt
  · change HasDerivAt (deriv (interfaceOrbit β).1)
      ((interfaceOrbit β).2 (x + m) ^ 2 * (interfaceOrbit β).1 (x + m) +
        (β : ℝ) * (interfaceOrbit β).1 (x + m) * ((interfaceOrbit β).1 (x + m) ^ 2 - 1))
      (x + m)
    rw [← h.2.2.1]
    exact (h.1.differentiable_deriv_two _).hasDerivAt
  · exact (h.2.1.differentiable (by norm_num) _).hasDerivAt
  · change HasDerivAt (deriv (interfaceOrbit β).2)
      (2 * (interfaceOrbit β).2 (x + m) * (interfaceOrbit β).1 (x + m) ^ 2) (x + m)
    rw [← h.2.2.2.1]
    exact (h.2.1.differentiable_deriv_two _).hasDerivAt

/-- Uniform Cauchy bounds for the actual half-height data on the whole
coupling interval. -/
theorem cauchy {β : Ioo (0 : ℝ) 4} {m : ℝ} (hm : (interfaceOrbit β).1 m = 1 / 2) :
    (interfaceOrbit β).2 m ≤ 80 ∧ |deriv (interfaceOrbit β).1 m| ≤ 80 ∧
    |deriv (interfaceOrbit β).2 m| ≤ 2 := by
  obtain ⟨hc, hs, hH⟩ := interfaceOrbit_characterization β
  have h : InterfaceSolution β (interfaceOrbit β) := (hc _).mpr rfl
  have hroot := Real.sqrt_le_sqrt β.property.2.le
  have hmid := InterfaceCauchyBounds.cauchy_data_at_half_height_le
    (β : ℝ) 4 (fun x => (interfaceOrbit β).1 (x + m)) (fun x => (interfaceOrbit β).2 (x + m))
    β.property.1 β.property.2.le
    (h.1.comp (contDiff_id.add contDiff_const)) (h.2.1.comp (contDiff_id.add contDiff_const))
    (fun x => (second_shift _ m x).trans (h.2.2.1 _))
    (by simpa only [zero_add] using hm) (fun x => ⟨(hs _).1, (hs _).2.1⟩)
    (fun x => by rw [deriv_comp_add_const]; exact (hs _).2.2.1.le)
    (fun x => (hs _).2.2.2.1)
    (fun x => by
      rw [deriv_comp_add_const]
      exact (neg_le_neg hroot).trans (hs _).2.2.2.2.1.le)
    (by rw [deriv_comp_add_const]; exact (hs _).2.2.2.2.2.1.le)
    (by rw [deriv_comp_add_const, deriv_comp_add_const, zero_add]; linarith only [hH m])
  have hsqrt : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  simpa only [deriv_comp_add_const, zero_add, hsqrt,
    show (16 : ℝ) * (4 + 1) = 80 by norm_num] using hmid

private theorem state_bound {β : Ioo (0 : ℝ) 4} {m : ℝ} (hm : (interfaceOrbit β).1 m = 1 / 2)
    (x : ℝ) : ‖CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 (x + m)‖ ≤
      82 + 2 * |x| := by
  obtain ⟨hc, hs, hH⟩ := interfaceOrbit_characterization β
  have h : InterfaceSolution β (interfaceOrbit β) := (hc _).mpr rfl
  have hd := h.2.1.differentiable (by norm_num)
  have hp (t : ℝ) : |deriv (interfaceOrbit β).2 t| ≤ 2 := by
    have hroot : Real.sqrt (β : ℝ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [β.property.2]⟩
    rw [abs_of_neg (hs t).2.2.2.2.2.1]
    linarith only [hroot, (hs t).2.2.2.2.1]
  have hosc : |(interfaceOrbit β).2 (x + m) - (interfaceOrbit β).2 m| ≤ 2 * |x| := by
    have hg := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ : t ∈ (univ : Set ℝ)) => hd t)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hp t)
      convex_univ (mem_univ m) (mem_univ (x + m))
    simpa only [add_sub_cancel_right, Real.norm_eq_abs] using hg
  have hg : (interfaceOrbit β).2 (x + m) ≤ 80 + 2 * |x| := by
    linarith only [(cauchy hm).1, (abs_le.mp hosc).2]
  let t := x + m
  have hg0 := (hs t).2.2.2.1
  have hφ := (hs t).1
  have hφu := (hs t).2.1
  have hf : (interfaceOrbit β).1 t ^ 2 ≤ 1 := by nlinarith only [hφ, hφu]
  have hv : (1 - (interfaceOrbit β).1 t ^ 2) ^ 2 ≤ 1 := by
    nlinarith only [hf, sq_nonneg ((interfaceOrbit β).1 t)]
  have he := mul_le_mul_of_nonneg_left hf (sq_nonneg ((interfaceOrbit β).2 t))
  have hk := mul_le_mul_of_nonneg_left hv β.property.1.le
  have hφp : |deriv (interfaceOrbit β).1 t| ≤ (interfaceOrbit β).2 t + 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (interfaceOrbit β).2 t + 2)).mp
    rw [sq_abs]
    nlinarith only [hH t, he, hk, hg0, β.property.2, sq_nonneg (deriv (interfaceOrbit β).2 t)]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 82 + 2 * |x|)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(interfaceOrbit β).1 t| ≤ _
    rw [abs_of_pos hφ]
    linarith only [hφu, abs_nonneg x]
  · change |deriv (interfaceOrbit β).1 t| ≤ _
    exact hφp.trans (by dsimp only [t]; linarith only [hg])
  · change |(interfaceOrbit β).2 t| ≤ _
    rw [abs_of_pos hg0]
    dsimp only [t]
    linarith only [hg]
  · change |deriv (interfaceOrbit β).2 t| ≤ _
    linarith only [hp t, abs_nonneg x]

/-- One subsequence converges uniformly on every compact interval,
without any advance estimate of the affine translation. -/
theorem compactness (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) :
    ∃ W : C(ℝ, Fin 4 → ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun n x => CHMOIVP.state (interfaceOrbit (βs (φ n))).1
          (interfaceOrbit (βs (φ n))).2 (x + m (βs (φ n))))
        (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T) := by
  let V : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨fun t => CHMOIVP.state (interfaceOrbit (βs n)).1 (interfaceOrbit (βs n)).2 (t + m (βs n)),
      continuous_iff_continuousAt.mpr fun t => (state_deriv _ _ t).continuousAt⟩
  let F : ℝ × (Fin 4 → ℝ) → Fin 4 → ℝ := fun p =>
    ![p.2 1, (p.2 2) ^ 2 * p.2 0 + p.1 * p.2 0 * ((p.2 0) ^ 2 - 1),
      p.2 3, 2 * p.2 2 * (p.2 0) ^ 2]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : ℝ × (Fin 4 → ℝ) => p.2 1)
      fun_prop
    · change Continuous (fun p : ℝ × (Fin 4 → ℝ) =>
        (p.2 2) ^ 2 * p.2 0 + p.1 * p.2 0 * ((p.2 0) ^ 2 - 1))
      fun_prop
    · change Continuous (fun p : ℝ × (Fin 4 → ℝ) => p.2 3)
      fun_prop
    · change Continuous (fun p : ℝ × (Fin 4 → ℝ) => 2 * p.2 2 * (p.2 0) ^ 2)
      fun_prop
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (V n : ℝ → Fin 4 → ℝ) (F (βs n, V n x)) x :=
    state_deriv (βs n) (m (βs n)) x
  have hb (n : ℕ) (x : ℝ) : ‖V n x‖ ≤ 82 + 2 * |x| := state_bound (hm _) _
  refine RealCurveCompactness.exists_strictMono_tendstoUniformlyOn_Icc V ?_
    (fun x => ⟨82 + 2 * |x|, fun n => hb n x⟩)
  intro x
  let T := |x| + 1
  have hmem : Icc (-T) T ∈ 𝓝 x :=
    Icc_mem_nhds (by dsimp only [T]; linarith only [neg_abs_le x])
      (by dsimp only [T]; linarith only [le_abs_self x])
  have hx : x ∈ Icc (-T) T := mem_of_mem_nhds hmem
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 4)).prod
    (isCompact_closedBall (0 : Fin 4 → ℝ) (82 + 2 * T))).exists_bound_of_continuousOn
      hF.continuousOn
  have hder (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖deriv (V n : ℝ → Fin 4 → ℝ) t‖ ≤ B := by
    rw [(hd n t).deriv]
    apply hB
    refine ⟨⟨(βs n).property.1.le, (βs n).property.2.le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖V n t‖ ≤ _
    linarith only [hb n t, abs_le.mpr ht]
  have hmod : Tendsto (fun y : ℝ => B * dist y x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => B * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self, mul_zero] using hc.tendsto x
  apply Metric.equicontinuousAt_of_continuity_modulus (fun y : ℝ => B * dist y x)
    hmod (fun n => (V n : ℝ → Fin 4 → ℝ))
  filter_upwards [hmem] with y hy n
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ Icc (-T) T) => (hd n t).differentiableAt)
    (hder n) (convex_Icc _ _) hx hy
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact hlip

end GiantVortex.Midpoint

end
