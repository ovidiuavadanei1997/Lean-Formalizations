module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import GiantVortex.BPSOrbitScalar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.BPS

private theorem affine_limit {P G : ℝ → ℝ}
    (hs : ∀ y, 0 < P y ∧ P y < 1 ∧ 0 < G y)
    (hp : ∀ y, HasDerivAt P (G y * P y) y)
    (hg : ∀ y, HasDerivAt G (P y ^ 2 - 1) y) :
    ∃ c : ℝ, Tendsto (fun y => G y + y) atBot (𝓝 c) := by
  have ha : StrictAnti G := strictAnti_of_hasDerivAt_neg hg fun y => by
    nlinarith only [(hs y).1, (hs y).2.1]
  have hpc : Continuous P := continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt
  have hgc : Continuous G := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have h0 := (hs 0).2.2
  have hint : IntegrableOn (fun y => P y ^ 2) (Iic 0) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_bounded (P 0 / G 0) 0
      (fun x => ((hpc.pow 2).intervalIntegrable x 0).1) tendsto_id
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have hc : Continuous (fun t => G t * P t / G 0) := (hgc.mul hpc).div_const _
    calc
      (∫ t in x..0, ‖P t ^ 2‖) ≤ ∫ t in x..0, G t * P t / G 0 := by
        apply intervalIntegral.integral_mono_on hx ((hpc.pow 2).norm.intervalIntegrable x 0)
          (hc.intervalIntegrable x 0)
        intro t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_div_iff₀ h0]
        have hpp := (hs t).1
        calc
          P t ^ 2 * G 0 ≤ P t * G 0 := mul_le_mul_of_nonneg_right
            (by nlinarith only [hpp, (hs t).2.1]) h0.le
          _ ≤ P t * G t := mul_le_mul_of_nonneg_left (ha.antitone ht.2) hpp.le
          _ = G t * P t := mul_comm _ _
      _ = P 0 / G 0 - P x / G 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hp t).div_const (G 0)) (hc.intervalIntegrable x 0)
      _ ≤ P 0 / G 0 := sub_le_self _ (div_nonneg (hs x).1.le h0.le)
  refine ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic ?_ hint⟩
  intro y _
  simpa only [sub_add_cancel] using (hg y).fun_add (hasDerivAt_id' y)

private theorem solution_of_first_order (β : Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    {P G : ℝ → ℝ} (hp : ∀ y, HasDerivAt P (G y * P y) y)
    (hg : ∀ y, HasDerivAt G (P y ^ 2 - 1) y)
    (hl : Tendsto P atBot (𝓝 0)) (ha : Tendsto (fun y => G y + y) atBot (𝓝 0))
    (hr : Tendsto P atTop (𝓝 1)) (hgr : Tendsto G atTop (𝓝 0)) :
    InterfaceSolution β (P, G) := by
  have dp : Differentiable ℝ P := fun y => (hp y).differentiableAt
  have dg : Differentiable ℝ G := fun y => (hg y).differentiableAt
  have ep : deriv P = fun y => G y * P y := funext fun y => (hp y).deriv
  have eg : deriv G = fun y => P y ^ 2 - 1 := funext fun y => (hg y).deriv
  have cp : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr
    ⟨dp, by rw [ep]; exact dg.continuous.mul dp.continuous⟩
  have cg : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨dg, by rw [eg]; exact (dp.continuous.pow 2).sub continuous_const⟩
  refine ⟨?_, ?_, ?_, ?_, hl, ?_, hr, hgr⟩
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    exact ⟨dp, by simp, ep.symm ▸ cg.mul cp⟩
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    exact ⟨dg, by simp, eg.symm ▸ (cp.pow 2).sub contDiff_const⟩
  · intro y
    dsimp only
    rw [ep, ((hg y).fun_mul (hp y)).deriv, hβ]
    ring
  · intro y
    dsimp only
    rw [eg, (((hp y).fun_pow 2).sub_const 1).deriv]
    ring
  · simpa only [hβ, Real.sqrt_one, one_mul] using ha

theorem first_order (β : Set.Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1) :
    ∀ y : ℝ, deriv (interfaceOrbit β).1 y = (interfaceOrbit β).2 y * (interfaceOrbit β).1 y ∧
      deriv (interfaceOrbit β).2 y = (interfaceOrbit β).1 y ^ 2 - 1 := by
  obtain ⟨P, G, hs, hp, hg, hl, hr, hgr⟩ := exists_untranslated_orbit
  obtain ⟨c, hc⟩ := affine_limit hs hp hg
  have hleft : Tendsto (fun y => y + c) atBot atBot :=
    tendsto_atBot_add_const_right atBot c tendsto_id
  have hright : Tendsto (fun y => y + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have ha : Tendsto (fun y => G (y + c) + y) atBot (𝓝 0) := by
    simpa only [Function.comp_def, ← add_assoc, add_sub_cancel_right, sub_self] using
      (hc.comp hleft).sub_const c
  let Q (y : ℝ) := P (y + c)
  let A (y : ℝ) := G (y + c)
  have hq (y) : HasDerivAt Q (A y * Q y) y := (hp (y + c)).comp_add_const y c
  have hA (y) : HasDerivAt A (Q y ^ 2 - 1) y := (hg (y + c)).comp_add_const y c
  have hsol := solution_of_first_order β hβ hq hA (hl.comp hleft) ha
    (hr.comp hright) (hgr.comp hright)
  have he := ((interfaceOrbit_characterization β).1 (Q, A)).mp hsol
  rw [← he]
  exact fun y => ⟨(hq y).deriv, (hA y).deriv⟩

end GiantVortex.BPS

end
