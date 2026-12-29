module

public import GiantVortex.WeberActualModelKernel
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.CompactOpen

/-! Joint continuity for the literal actual-model kernel. The parameter space is
arbitrary. Positivity and joint continuity of the actual input family produce
the inverse-square continuity and every finite-interval integral below. -/

public section

open Set MeasureTheory
open scoped Topology

attribute [local instance] Measure.Subtype.measureSpace

namespace GiantVortex.ActualKernelParameterContinuity

private theorem unit_integral_continuous :
    Continuous (fun f : C(Icc (0 : ℝ) 1, ℝ) => ∫ s : Icc (0 : ℝ) 1, f s) := by
  let : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have h := (MeasureTheory.continuous_integral
    (μ := (volume : Measure (Icc (0 : ℝ) 1))) (G := ℝ)).comp
    (ContinuousMap.toLp (E := ℝ) 1 (volume : Measure (Icc (0 : ℝ) 1)) ℝ).continuous
  exact h.congr (fun f => integral_congr_ae
    (ContinuousMap.coeFn_toLp (E := ℝ) (𝕜 := ℝ) (p := 1) volume f))

theorem interval_primitive_joint_continuous {A : Type*} [TopologicalSpace A]
    (f : A → ℝ → ℝ) (hf : Continuous (fun p : A × ℝ => f p.1 p.2)) :
    Continuous (fun p : A × ℝ => ∫ s in (0 : ℝ)..p.2, f p.1 s) := by
  let H : C((A × ℝ) × Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p => f p.1.1 (p.1.2 * (p.2 : ℝ)),
      hf.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.mul (continuous_subtype_val.comp continuous_snd)))⟩
  have hH : Continuous (fun p : A × ℝ => ∫ s : Icc (0 : ℝ) 1, H.curry p s) :=
    unit_integral_continuous.comp H.curry.continuous
  have hcont := continuous_snd.mul hH
  refine hcont.congr ?_
  intro p
  change p.2 * (∫ s : Icc (0 : ℝ) 1, f p.1 (p.2 * (s : ℝ))) = _
  rw [integral_subtype (s := Icc (0 : ℝ) 1) measurableSet_Icc
    (fun s : ℝ => f p.1 (p.2 * s)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (f p.1) p.2 (a := 0) (b := 1))

theorem clamp_family_joint_continuous {A : Type*} [TopologicalSpace A] {c : ℝ}
    (D : A → C(Iic c, ℝ))
    (hD : Continuous (fun p : A × Iic c => D p.1 p.2)) :
    Continuous (fun p : A × ℝ => WeberActualModelKernel.clamp (D p.1) p.2) := by
  exact hD.comp (continuous_fst.prodMk
    ((continuous_snd.min continuous_const).subtype_mk _))

theorem inverse_square_family_joint_continuous {A : Type*} [TopologicalSpace A] {c : ℝ}
    (D : A → C(Iic c, ℝ))
    (hD : Continuous (fun p : A × Iic c => D p.1 p.2))
    (hpos : ∀ a x, 0 < D a x) :
    Continuous (fun p : A × ℝ => (WeberActualModelKernel.clamp (D p.1) p.2 ^ 2)⁻¹) := by
  exact ((clamp_family_joint_continuous D hD).pow 2).inv₀
    (fun p => pow_ne_zero 2 (WeberActualModelKernel.clamp_pos (D p.1) (hpos p.1) p.2).ne')

theorem kernel_family_joint_continuous {A : Type*} [TopologicalSpace A] {c : ℝ}
    (D : A → C(Iic c, ℝ))
    (hD : Continuous (fun p : A × Iic c => D p.1 p.2))
    (hpos : ∀ a x, 0 < D a x) :
    Continuous (fun p : A × (ℝ × ℝ) =>
      WeberActualModelKernel.kernel (D p.1) p.2.1 p.2.2) := by
  have hclamp := clamp_family_joint_continuous D hD
  have hprimitive := interval_primitive_joint_continuous
    (fun a s => (WeberActualModelKernel.clamp (D a) s ^ 2)⁻¹)
    (inverse_square_family_joint_continuous D hD hpos)
  have hcont : Continuous (fun p : A × (ℝ × ℝ) =>
      WeberActualModelKernel.clamp (D p.1) p.2.2 ^ 2 *
        ((∫ s in (0 : ℝ)..max p.2.2 p.2.1,
            (WeberActualModelKernel.clamp (D p.1) s ^ 2)⁻¹) -
          ∫ s in (0 : ℝ)..p.2.2,
            (WeberActualModelKernel.clamp (D p.1) s ^ 2)⁻¹)) :=
    ((hclamp.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2).mul
      ((hprimitive.comp (continuous_fst.prodMk
          (continuous_snd.snd.max continuous_snd.fst))).sub
        (hprimitive.comp (continuous_fst.prodMk continuous_snd.snd)))
  exact hcont.congr (fun p =>
    (WeberActualModelKernel.kernel_primitive_identity (D p.1) (hpos p.1)
      p.2.1 p.2.2).symm)

end GiantVortex.ActualKernelParameterContinuity

end
