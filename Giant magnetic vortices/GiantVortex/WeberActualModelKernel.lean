module

public import GiantVortex.PrivateWeberModelAsymptotics
public import GiantVortex.Frozen.WeberModelScalarWellDefinedV1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary actual-model comparison and literal Volterra kernel helpers.
No physical model solution is selected by a definition. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.WeberActualModelKernel

@[expose] noncomputable def clamp {c : ℝ} (D : C(Iic c, ℝ)) (t : ℝ) : ℝ :=
  D ⟨min t c, min_le_right t c⟩

@[expose] noncomputable def kernel {c : ℝ} (D : C(Iic c, ℝ)) (x t : ℝ) : ℝ :=
  clamp D t ^ 2 * ∫ s : ℝ in Icc t x, (clamp D s ^ 2)⁻¹

theorem clamp_continuous {c : ℝ} (D : C(Iic c, ℝ)) : Continuous (clamp D) := by
  exact D.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)

theorem clamp_apply {c t : ℝ} (D : C(Iic c, ℝ)) (ht : t ≤ c) :
    clamp D t = D ⟨t, ht⟩ := by
  simp only [clamp, min_eq_left ht]

theorem clamp_pos {c : ℝ} (D : C(Iic c, ℝ)) (hD : ∀ x, 0 < D x) (t : ℝ) :
    0 < clamp D t := hD _

theorem inverseSquare_continuous {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ x, 0 < D x) : Continuous (fun s : ℝ => (clamp D s ^ 2)⁻¹) := by
  exact ((clamp_continuous D).pow 2).inv₀
    (fun s => pow_ne_zero 2 (clamp_pos D hD s).ne')

theorem kernel_nonneg {c : ℝ} (D : C(Iic c, ℝ)) (x t : ℝ) :
    0 ≤ kernel D x t := by
  apply mul_nonneg (sq_nonneg _)
  exact setIntegral_nonneg measurableSet_Icc (fun _ _ => inv_nonneg.mpr (sq_nonneg _))

theorem kernel_eq_zero_of_lt {c : ℝ} (D : C(Iic c, ℝ)) {x t : ℝ} (hxt : x < t) :
    kernel D x t = 0 := by
  simp only [kernel, Icc_eq_empty_of_lt hxt, setIntegral_empty, mul_zero]

theorem kernel_diagonal {c : ℝ} (D : C(Iic c, ℝ)) (x : ℝ) : kernel D x x = 0 := by
  simp [kernel]

theorem kernel_primitive_identity {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ x, 0 < D x) (x t : ℝ) :
    kernel D x t = clamp D t ^ 2 *
      ((∫ s : ℝ in (0 : ℝ)..max t x, (clamp D s ^ 2)⁻¹) -
        ∫ s : ℝ in (0 : ℝ)..t, (clamp D s ^ 2)⁻¹) := by
  have hc := inverseSquare_continuous D hD
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t (max t x))
  have hdiff : ((∫ s : ℝ in (0 : ℝ)..max t x, (clamp D s ^ 2)⁻¹) -
      ∫ s : ℝ in (0 : ℝ)..t, (clamp D s ^ 2)⁻¹) =
      ∫ s : ℝ in t..max t x, (clamp D s ^ 2)⁻¹ := by
    linarith only [hi]
  rw [hdiff]
  by_cases htx : t ≤ x
  · rw [max_eq_right htx, intervalIntegral.integral_of_le htx,
      ← integral_Icc_eq_integral_Ioc]
    rfl
  · rw [max_eq_left (le_of_not_ge htx), intervalIntegral.integral_same, mul_zero,
      kernel_eq_zero_of_lt D (lt_of_not_ge htx)]

theorem kernel_joint_continuous {c : ℝ} (D : C(Iic c, ℝ)) (hD : ∀ x, 0 < D x) :
    Continuous (fun p : ℝ × ℝ => kernel D p.1 p.2) := by
  have hF : Continuous (fun u : ℝ => ∫ s : ℝ in (0 : ℝ)..u, (clamp D s ^ 2)⁻¹) :=
    (intervalIntegral.differentiable_integral_of_continuous
      (inverseSquare_continuous D hD)).continuous
  have hcont : Continuous (fun p : ℝ × ℝ => clamp D p.2 ^ 2 *
      ((∫ s : ℝ in (0 : ℝ)..max p.2 p.1, (clamp D s ^ 2)⁻¹) -
        ∫ s : ℝ in (0 : ℝ)..p.2, (clamp D s ^ 2)⁻¹)) :=
    (((clamp_continuous D).comp continuous_snd).pow 2).mul
      ((hF.comp (continuous_snd.max continuous_fst)).sub (hF.comp continuous_snd))
  exact hcont.congr (fun p => (kernel_primitive_identity D hD p.1 p.2).symm)

theorem scalar_model_comparison (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
    ∀ D E : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (Iic (-κ)) (x : ℝ)) →
      Tendsto (fun x : Iic (-κ) => D x /
        (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) →
      ∀ x : Iic (-κ),
        (5 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) x ≤ D x ∧
        0 < D x ∧ D x ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) x := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm x
  let V : C(Iic (-κ), ℝ × ℝ) :=
    ⟨fun x => (D x, E x), D.continuous.prodMk E.continuous⟩
  have hraw := PrivateWeberModelAsymptotics.model_weber_raw_estimates ν V ⟨hDE, hnorm⟩ x
  have hnum := PrivateWeberModelCutoff.model_cutoff_estimates ν
  have hκpos : 0 < κ := hnum.2.1
  have hxneg : (x : ℝ) < 0 := x.property.trans_lt (neg_neg_of_pos hκpos)
  have hmpos := PrivateWeberModelKernel.weight_pos (ν : ℝ) hxneg
  have hsquare : κ ^ 2 ≤ (x : ℝ) ^ 2 := by
    have hxle : (x : ℝ) ≤ -κ := x.property
    have hbase : κ ≤ -(x : ℝ) := by linarith only [hxle]
    simpa only [neg_sq] using (sq_le_sq₀ hκpos.le (neg_pos.mpr hxneg).le).2 hbase
  have hrel : 8 * |a * (a - 1)| / (7 * (x : ℝ) ^ 2) ≤ (2 / 7 : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_ne_zero hxneg.ne))).2
    have hcut : 4 * |a * (a - 1)| ≤ κ ^ 2 := hnum.2.2.2.1
    linarith only [hcut, hsquare]
  have h := hraw
  rw [← PrivateWeberStateBounds.weight_eq_goal_normalizer (ν : ℝ) hxneg] at h
  dsimp only [V] at h
  have hu : D x / PrivateWeberModelKernel.weight (ν : ℝ) x - 1 ≤ (2 / 7 : ℝ) :=
    (le_abs_self _).trans (h.2.2.1.trans hrel)
  refine ⟨h.1, h.2.1, ?_⟩
  have hquot : D x / PrivateWeberModelKernel.weight (ν : ℝ) x ≤ (9 / 7 : ℝ) := by
    linarith only [hu]
  exact (div_le_iff₀ hmpos).1 hquot

end GiantVortex.WeberActualModelKernel

end
