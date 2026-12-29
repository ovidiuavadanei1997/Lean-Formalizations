module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import GiantVortex.GroundCutoffRigidity
import GiantVortex.InterfaceReverseScaling
import GiantVortex.InterfaceSmoothness
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lemma 3.7 by the compactly supported quadratic form and the scaled
cutoff. The sign change takes (ξ, ψ) to (ξ, −ψ). Convexity and the affine
left endpoint then fix the coefficient of translation. -/

public section

open Filter
open scoped Topology

namespace GiantVortex.GroundCutoff

/-- Every bounded classical Jacobi field of the canonical interface is one
common translation multiple. The two endpoint conditions force zero. -/
theorem bounded_interface_kernel :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (V : (ℝ → ℝ) × (ℝ → ℝ)),
    ContDiff ℝ 2 V.1 → ContDiff ℝ 2 V.2 →
    (∀ y : ℝ, deriv (deriv V.1) y =
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * V.1 y +
        2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.2 y) →
    (∀ y : ℝ, deriv (deriv V.2) y =
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.1 y +
        2 * (interfaceOrbit β).1 y ^ 2 * V.2 y) →
    (∃ M : ℝ, ∀ y : ℝ, |V.1 y| + |V.2 y| ≤ M) →
    (∃ a : ℝ, ∀ y : ℝ,
      V.1 y = a * deriv (interfaceOrbit β).1 y ∧
      V.2 y = a * deriv (interfaceOrbit β).2 y) ∧
    ((Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0)) →
      V = (0, 0)) := by
  intro β V hξ hψ hξode hψode hbounded
  let U := interfaceOrbit β
  have hU : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 U).mpr rfl
  have hs := (interfaceOrbit_characterization β).2.1
  obtain ⟨hp, hq, hground⟩ :=
    InterfaceSmoothness.differentiated_equations (β : ℝ) U.1 U.2 hU.1 hU.2.1
      (fun x => ⟨hU.2.2.1 x, hU.2.2.2.1 x⟩)
  let c : ℝ → ℝ := fun x => 4 * U.2 x * U.1 x
  have hc : Continuous c := (continuous_const.fun_mul hU.2.1.continuous).fun_mul hU.1.continuous
  have hcpos (x : ℝ) : 0 < c x := mul_pos (mul_pos (by norm_num) (hs x).2.2.2.1) (hs x).1
  have hweighted (x : ℝ) :
      2 * deriv (deriv V.1) x =
        2 * (U.2 x ^ 2 + (β : ℝ) * (3 * U.1 x ^ 2 - 1)) * V.1 x - c x * (-V.2 x) ∧
      deriv (deriv (fun y => -V.2 y)) x =
        2 * U.1 x ^ 2 * (-V.2 x) - c x * V.1 x := by
    unfold c U
    constructor
    · rw [hξode]
      ring
    · have hneg : deriv (fun y => -V.2 y) = fun y => -deriv V.2 y := by
        funext y
        rw [deriv.fun_neg]
      rw [hneg, deriv.fun_neg, hψode]
      ring
  obtain ⟨M, hM⟩ := hbounded
  have hM' (x : ℝ) : |V.1 x| ≤ M ∧ |-V.2 x| ≤ M := by
    rw [abs_neg]
    constructor <;> linarith only [hM x, abs_nonneg (V.1 x), abs_nonneg (V.2 x)]
  obtain ⟨a, hprop⟩ := proportional hp hq (fun x => (hs x).2.2.1)
    (fun x => neg_pos.mpr (hs x).2.2.2.2.2.1) hc hcpos hground hξ hψ.neg hweighted hM'
  have ha (x : ℝ) : V.1 x = a * deriv U.1 x ∧ V.2 x = a * deriv U.2 x := by
    refine ⟨(hprop x).1, ?_⟩
    simpa only [mul_neg, neg_inj] using (hprop x).2
  refine ⟨⟨a, ha⟩, ?_⟩
  rintro ⟨hψleft, _⟩
  let f : ℝ → ℝ := fun x => U.2 (-x)
  have hf : ContDiff ℝ 2 f := hU.2.1.comp contDiff_id.neg
  have hfd : deriv f = fun x => -deriv U.2 (-x) := by
    funext x
    exact deriv_comp_neg U.2 x
  have hfdd (x : ℝ) : deriv (deriv f) x = deriv (deriv U.2) (-x) := by
    rw [hfd, deriv.fun_neg, deriv_comp_neg, neg_neg]
  have haff : Tendsto (fun x : ℝ => f x - (Real.sqrt (β : ℝ) * x + 0))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, f, add_zero, mul_neg, sub_eq_add_neg] using
      hU.2.2.2.2.2.1.comp tendsto_neg_atTop_atBot
  have hcurv : ∀ᶠ x : ℝ in atTop, 0 ≤ deriv (deriv f) x := by
    apply Eventually.of_forall
    intro x
    rw [hfdd]
    exact (hs (-x)).2.2.2.2.2.2.le
  have hflimit := tendsto_deriv_of_affine_of_eventually_nonneg_second
    f (Real.sqrt (β : ℝ)) 0 hf haff hcurv
  have hneg : Tendsto (fun y : ℝ => -deriv U.2 y) atBot
      (𝓝 (Real.sqrt (β : ℝ))) := by
    simpa only [Function.comp_def, hfd, neg_neg] using
      hflimit.comp tendsto_neg_atBot_atTop
  have hΓleft : Tendsto (deriv U.2) atBot (𝓝 (-Real.sqrt (β : ℝ))) := by
    simpa only [neg_neg] using hneg.neg
  have hψrep : V.2 = fun y => a * deriv U.2 y := funext fun y => (ha y).2
  have hzero : a * (-Real.sqrt (β : ℝ)) = 0 :=
    tendsto_nhds_unique (hΓleft.const_mul a) (by simpa only [hψrep] using hψleft)
  have ha0 : a = 0 := (mul_eq_zero.mp hzero).resolve_right
    (neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr β.property.1)))
  apply Prod.ext
  · funext y
    simpa only [ha0, zero_mul, Pi.zero_apply] using (ha y).1
  · funext y
    simpa only [ha0, zero_mul, Pi.zero_apply] using (ha y).2

end GiantVortex.GroundCutoff

end
