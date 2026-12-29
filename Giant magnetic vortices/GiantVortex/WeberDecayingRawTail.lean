module

public import GiantVortex.Frozen.WeberMatchingV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
import GiantVortex.PrivateGaussianMomentsBounds
import GiantVortex.PrivateWeberRawUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unrestricted decaying competitors are classified by the complete Weber
basis. The dominant coefficient is excluded using its literal asymptotic. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

theorem exists_decaying_raw_weber_classification (ν : Ioi (0 : ℝ)) (c : ℝ) :
    ∃ b : ℝ, b < c ∧ ∃ V : C(Iic b, ℝ × ℝ),
      (∀ x : Iic b, 0 < (V x).1) ∧
      ∀ u up : ℝ → ℝ, ContinuousOn u (Iic c) → ContinuousOn up (Iic c) →
        (∀ x ∈ Iio c, HasDerivAt u (up x) x ∧
          HasDerivAt up ((x ^ 2 / 4 - (ν : ℝ) / 2) * u x) x) →
        Tendsto u atBot (𝓝 0) →
        ∃ A : ℝ, ∀ x : Iic b, (u x, up x) = A • V x := by
  obtain ⟨hκ, D, hDchar, hDpos, _hDerr, _hDjet, Cν, hCν, B, hB, hmatch⟩ := weber_matching ν
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
  let X : ℝ := max κ (-c) + 1
  have hX : κ ≤ X := by dsimp only [X]; linarith only [le_max_left κ (-c)]
  have hXc : -X < c := by dsimp only [X]; linarith only [le_max_right κ (-c)]
  obtain ⟨U, hU, hUnorm, _hUclass, hUerr, _hUomega, _hUGauss, Y, hXY, hYpos, hcomp⟩ :=
    hmatch X hX 0 (by simp)
  obtain ⟨V, _hV, _hVliteral, _hWronskian, hBasis, hDominant⟩ :=
    hcomp ⟨-Y, le_rfl⟩
  have hYc : -Y < c := (neg_le_neg hXY).trans_lt hXc
  let UY : C(Iic (-Y), ℝ × ℝ) :=
    U.comp ⟨fun x => ⟨(x : ℝ), x.property.trans (neg_le_neg hXY)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hUYpos : ∀ x : Iic (-Y), 0 < (UY x).1 := hYpos
  have hscale0 (r : ℝ) : Tendsto
      (fun x : ℝ => |x| ^ r * Real.exp (-(x ^ 2) / 4)) atBot (𝓝 0) := by
    have hh := (PrivateGaussianMoments.density_tendsto_zero r
      (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_neg_atBot_atTop
    apply hh.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, PrivateGaussianMoments.density]
    rw [abs_of_nonpos hx]
    congr 1
    congr 1
    ring
  have hDnorm := ((hDchar D).2 rfl).2
  have hD0 : Tendsto D (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 0) := by
    have hh := hDnorm.mul ((hscale0 a).comp tendsto_comap)
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with x hx
    exact div_mul_cancel₀ (D x)
      (mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) a).ne' (Real.exp_ne_zero _))
  have hDrestrict0 : Tendsto
      (fun x : Iic (-X) => D ⟨(x : ℝ), x.property.trans (neg_le_neg hX)⟩)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) :=
    hD0.comp (tendsto_comap_iff.mpr tendsto_comap)
  have hU0 : Tendsto (fun x : Iic (-X) => (U x).1)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) := by
    have hn := ((hUnorm U).2 rfl).2
    have hh := hn.mul hDrestrict0
    simp only [mul_zero] at hh
    apply hh.congr'
    exact Filter.Eventually.of_forall (fun x => div_mul_cancel₀ (U x).1
      (hDpos ⟨(x : ℝ), x.property.trans (neg_le_neg hX)⟩).ne')
  have hUY0 : Tendsto (fun x : Iic (-Y) => (UY x).1)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) :=
    hU0.comp (tendsto_comap_iff.mpr tendsto_comap)
  let S : Iic (-Y) → ℝ := fun x =>
    -Real.rpow |(x : ℝ)| (-((ν : ℝ) + 1) / 2) * Real.exp ((x : ℝ) ^ 2 / 4)
  have hVbound : ∀ᶠ x : Iic (-Y) in comap (fun x : Iic (-Y) => (x : ℝ)) atBot,
      |(V x).1 / S x - 1| ≤ B 1 1 / |(x : ℝ)| ^ 2 :=
    hDominant 1 1 (by norm_num) (by norm_num) (by
      intro x
      simpa only [ContinuousMap.zero_apply, abs_zero, one_mul, neg_one_mul] using (Real.exp_pos (-(x : ℝ) ^ 2)).le)
  have hbound0 : Tendsto (fun x : Iic (-Y) => B 1 1 / |(x : ℝ)| ^ 2)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_abs_atBot_atTop.comp tendsto_comap)).const_div_atTop (B 1 1)
  have hVratio : Tendsto (fun x : Iic (-Y) => (V x).1 / S x)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 1) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero'
      (Filter.Eventually.of_forall (fun x => abs_nonneg ((V x).1 / S x - 1))) hVbound hbound0
  have hSinv : ∀ x : Iic (-Y), (S x)⁻¹ =
      -(|(x : ℝ)| ^ (((ν : ℝ) + 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)) := by
    intro x
    simp only [S, Real.rpow_eq_pow, neg_div, Real.rpow_neg (abs_nonneg _), mul_inv, inv_neg, inv_inv,
      ← Real.exp_neg, neg_mul]
  have hSinv0 : Tendsto (fun x : Iic (-Y) => (S x)⁻¹)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) := by
    simpa only [hSinv, neg_zero, Function.comp_apply] using ((hscale0 (((ν : ℝ) + 1) / 2)).comp tendsto_comap).neg
  refine ⟨-Y, hYc, UY, hUYpos, ?_⟩
  intro u up huc hupc hjet hu0
  let W : C(Iic (-Y), ℝ × ℝ) :=
    ⟨fun x => (u x, up x),
      (continuousOn_iff_continuous_domRestrict.mp (huc.mono (Iic_subset_Iic.mpr hYc.le))).prodMk
        (continuousOn_iff_continuous_domRestrict.mp (hupc.mono (Iic_subset_Iic.mpr hYc.le)))⟩
  have hWsol : ∀ x : Iic (-Y),
      HasDerivWithinAt (fun t => (W ⟨min t (-Y), min_le_right _ _⟩).1)
        (W x).2 (Iic (-Y)) (x : ℝ) ∧
      HasDerivWithinAt (fun t => (W ⟨min t (-Y), min_le_right _ _⟩).2)
        (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (W x).1) (Iic (-Y)) (x : ℝ) := by
    intro x
    have hj := hjet x (x.property.trans_lt hYc)
    constructor
    · exact hj.1.hasDerivWithinAt.congr_of_mem (by
        intro t ht
        change u (min t (-Y)) = u t
        rw [min_eq_left ht]) x.property
    · exact hj.2.hasDerivWithinAt.congr_of_mem (by
        intro t ht
        change up (min t (-Y)) = up t
        rw [min_eq_left ht]) x.property
  obtain ⟨ab, hab, _hab_unique⟩ := hBasis W (by
    intro x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.zero_apply, add_zero] using hWsol x)
  change W = ab.1 • UY + ab.2 • V at hab
  have hW0 : Tendsto (fun x : Iic (-Y) => (W x).1)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) := hu0.comp tendsto_comap
  have hWratio0 : Tendsto (fun x : Iic (-Y) => (W x).1 / S x)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hW0.mul hSinv0
  have hUYratio0 : Tendsto (fun x : Iic (-Y) => (UY x).1 / S x)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hUY0.mul hSinv0
  have hmix : Tendsto (fun x : Iic (-Y) => (W x).1 / S x)
      (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 ab.2) := by
    have hh := (hUYratio0.const_mul ab.1).add (hVratio.const_mul ab.2)
    simp only [mul_zero, mul_one, zero_add] at hh
    apply hh.congr'
    exact Filter.Eventually.of_forall (fun x => by
      rw [hab]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Prod.fst_add,
        Prod.smul_fst, smul_eq_mul]
      ring)
  have hbzero : ab.2 = 0 := by
    have : NeBot (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) := by
      rw [← Filter.atBot_Iic_eq]
      infer_instance
    exact tendsto_nhds_unique hmix hWratio0
  refine ⟨ab.1, ?_⟩
  intro x
  change W x = ab.1 • UY x
  rw [hab, hbzero, zero_smul, add_zero, ContinuousMap.smul_apply]

end GiantVortex
end
