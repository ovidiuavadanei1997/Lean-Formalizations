module

public import GiantVortex.LeftlineKernelBCFOperatorV1
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Ring

/-! Uniform actual L1 row differences control the operator norm on the
same bounded-continuous carrier. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.KernelBCFOperator

variable {Y : ℝ}

theorem norm_kernelOperator_sub_le
    (K L : Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
    (hL : Continuous (fun z : Ici Y × Ici (0 : ℝ) => L z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hKBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
    (hLBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |L y t| ≤ w t)
    (C : ℝ)
    (hKMass : ∀ y : Ici Y, (∫ t : ℝ in Ici 0, |K y (projIci 0 t)|) ≤ C)
    (hLMass : ∀ y : Ici Y, (∫ t : ℝ in Ici 0, |L y (projIci 0 t)|) ≤ C)
    (hC : 0 ≤ C) (δ : ℝ) (hδ : 0 ≤ δ)
    (hDiff : ∀ y : Ici Y,
      (∫ t : ℝ in Ici 0, |K y (projIci 0 t) - L y (projIci 0 t)|) ≤ δ) :
    ‖kernelOperator K hK w hw hKBound C hKMass hC -
      kernelOperator L hL w hw hLBound C hLMass hC‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro F
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hδ (norm_nonneg F))).2
  intro y
  change ‖(∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t))) -
    (∫ t : ℝ in Ici 0, L y (projIci 0 t) * F (projIci Y (Y + t)))‖ ≤ δ * ‖F‖
  rw [← integral_sub (kernel_mul_integrableOn K hK w hw hKBound F y)
    (kernel_mul_integrableOn L hL w hw hLBound F y)]
  have heq :
      (fun t : ℝ => K y (projIci 0 t) * F (projIci Y (Y + t)) -
        L y (projIci 0 t) * F (projIci Y (Y + t))) =
      (fun t : ℝ => (K y (projIci 0 t) - L y (projIci 0 t)) * F (projIci Y (Y + t))) := by
    funext t
    ring
  rw [heq]
  have hi := (((kernel_integrableOn K hK w hw hKBound y).sub
    (kernel_integrableOn L hL w hw hLBound y)).abs).mul_const ‖F‖
  have hb : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖(K y (projIci 0 t) - L y (projIci 0 t)) * F (projIci Y (Y + t))‖ ≤
        |K y (projIci 0 t) - L y (projIci 0 t)| * ‖F‖ := by
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  have h := norm_integral_le_of_norm_le hi hb
  simp only [Pi.sub_apply] at h
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hDiff y) (norm_nonneg F))

set_option backward.isDefEq.respectTransparency false in
theorem continuous_kernelOperator_of_l1_rows
    {A : Type*} [MetricSpace A]
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : ∀ a : A, Continuous (fun z : Ici Y × Ici (0 : ℝ) => K a z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (C : ℝ)
    (hMass : ∀ (a : A) (y : Ici Y), (∫ t : ℝ in Ici 0, |K a y (projIci 0 t)|) ≤ C)
    (hC : 0 ≤ C)
    (hRows : ∀ (b : A) (ε : ℝ), 0 < ε →
      ∀ᶠ a in 𝓝 b, ∀ y : Ici Y,
        (∫ t : ℝ in Ici 0, |K a y (projIci 0 t) - K b y (projIci 0 t)|) < ε) :
    Continuous (fun a : A => kernelOperator (K a) (hK a) w hw (hBound a) C (hMass a) hC) := by
  rw [continuous_iff_continuousAt]
  intro b
  change Tendsto
    (fun a : A => kernelOperator (K a) (hK a) w hw (hBound a) C (hMass a) hC)
    (𝓝 b) (𝓝 (kernelOperator (K b) (hK b) w hw (hBound b) C (hMass b) hC))
  apply (Metric.tendsto_nhds
    (u := fun a : A => kernelOperator (K a) (hK a) w hw (hBound a) C (hMass a) hC)
    (a := kernelOperator (K b) (hK b) w hw (hBound b) C (hMass b) hC)
    (f := 𝓝 b)).mpr
  intro ε hε
  filter_upwards [hRows b (ε / 2) (half_pos hε)] with a ha
  rw [dist_eq_norm
    (kernelOperator (K a) (hK a) w hw (hBound a) C (hMass a) hC)
    (kernelOperator (K b) (hK b) w hw (hBound b) C (hMass b) hC)]
  exact (norm_kernelOperator_sub_le (K a) (K b) (hK a) (hK b) w hw
    (hBound a) (hBound b) C (hMass a) (hMass b) hC (ε / 2)
    (half_pos hε).le (fun y => (ha y).le)).trans_lt (half_lt_self hε)

end GiantVortex.KernelBCFOperator

end
