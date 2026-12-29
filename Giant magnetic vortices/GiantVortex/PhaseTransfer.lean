module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.InterfaceRightTailBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter

namespace GiantVortex.Midpoint

private theorem unit_secant {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hdd : ∀ t ≤ -1, 0 ≤ deriv (deriv f) t) {y : ℝ} (hy : y ≤ -2) :
    f y + deriv f y ≤ f (y + 1) := by
  have hd := hf.differentiable (by decide)
  have hc : ConvexOn ℝ (Iic (-1)) f :=
    convexOn_of_deriv2_nonneg' (convex_Iic _) hd.differentiableOn
      hf.differentiable_deriv_two.differentiableOn (fun t ht => hdd t ht)
  have hs := hc.deriv_le_slope (show y ≤ -1 by linarith only [hy])
    (show y + 1 ≤ -1 by linarith only [hy]) (by linarith : y < y + 1) (hd y)
  rw [slope_def_field, show y + 1 - y = 1 by ring, div_one] at hs
  linarith only [hs]

private theorem left_step (β : Ioo (0 : ℝ) 4) {y : ℝ} (hy : y ≤ -2) :
    let U := interfaceOrbit β
    |U.1 y| + |deriv U.1 y| + |U.2 y + Real.sqrt (β : ℝ) * y| +
      |deriv U.2 y + Real.sqrt (β : ℝ)| ≤
        |U.1 (y + 1)| + |U.2 (y + 1) + Real.sqrt (β : ℝ) * (y + 1)| := by
  intro U
  have hU : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hs := (interfaceOrbit_characterization β).2.1
  let g (t : ℝ) := U.2 t + Real.sqrt (β : ℝ) * t
  have hg : ContDiff ℝ 2 g := hU.2.1.add (contDiff_const.mul contDiff_id)
  have hd (t) : HasDerivAt g (deriv U.2 t + Real.sqrt (β : ℝ)) t := by
    simpa only [mul_one] using (hU.2.1.differentiable (by decide) t).hasDerivAt.fun_add
      ((hasDerivAt_id' t).const_mul (Real.sqrt (β : ℝ)))
  have hp (t) : 0 ≤ deriv U.2 t + Real.sqrt (β : ℝ) :=
    neg_le_iff_add_nonneg.mp (hs t).2.2.2.2.1.le
  have hm : Monotone g := monotone_of_hasDerivAt_nonneg hd hp
  have hn (t) : 0 ≤ g t := by
    apply le_of_tendsto hU.2.2.2.2.2.1
    filter_upwards [eventually_le_atBot t] with s hst
    exact hm hst
  have hgdd (t : ℝ) (_ : t ≤ -1) : 0 ≤ deriv (deriv g) t := by
    rw [show deriv g = fun s => deriv U.2 s + Real.sqrt (β : ℝ) from funext fun s => (hd s).deriv,
      ((hU.2.1.differentiable_deriv_two t).hasDerivAt.add_const _).deriv]
    exact (hs t).2.2.2.2.2.2.le
  have hΦdd (t : ℝ) (ht : t ≤ -1) : 0 ≤ deriv (deriv U.1) t := by
    have hl := hn t
    dsimp only [g] at hl
    have hlower : Real.sqrt (β : ℝ) ≤ U.2 t := by
      linarith only [hl, mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (β : ℝ))]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlower 2
    rw [Real.sq_sqrt β.property.1.le] at hsq
    rw [hU.2.2.1]
    have hpos : 0 ≤ U.1 t := (hs t).1.le
    nlinarith only [mul_le_mul_of_nonneg_right hsq hpos,
      mul_nonneg (mul_nonneg β.property.1.le hpos) (sq_nonneg (U.1 t))]
  have hf := unit_secant hU.1 hΦdd hy
  have hr := unit_secant hg hgdd hy
  rw [(hd y).deriv] at hr
  change |U.1 y| + |deriv U.1 y| + |g y| + |deriv U.2 y + Real.sqrt (β : ℝ)| ≤
    |U.1 (y + 1)| + |g (y + 1)|
  rw [abs_of_pos (hs y).1, abs_of_pos (hs y).2.2.1, abs_of_nonneg (hn y),
    abs_of_nonneg (hp y), abs_of_pos (hs _).1, abs_of_nonneg (hn _), add_assoc
      (U.1 y + deriv U.1 y)]
  exact add_le_add hf hr

private theorem scalar_velocity (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    let U := interfaceOrbit β
    |deriv U.1 y| ≤ |U.2 y| + 2 := by
  intro U
  have hs := (interfaceOrbit_characterization β).2.1 y
  have he := (interfaceOrbit_characterization β).2.2 y
  have hs₁ : U.1 y ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1.le hs.2.1.le 2
  have hs₂ : (1 - U.1 y ^ 2) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hs₁)
      (sub_le_self 1 (sq_nonneg (U.1 y))) 2
  have hg := mul_le_mul_of_nonneg_left hs₁ (sq_nonneg (U.2 y))
  have hv := mul_le_mul_of_nonneg_left hs₂ (half_pos β.property.1).le
  apply abs_le_of_sq_le_sq _ (by positivity)
  dsimp only [U] at *
  nlinarith only [he, hg, hv, β.property.2, sq_nonneg (deriv (interfaceOrbit β).2 y),
    abs_nonneg ((interfaceOrbit β).2 y), sq_abs ((interfaceOrbit β).2 y)]

private theorem strip_bounds (β : Ioo (0 : ℝ) 4) {s M y : ℝ}
    (hs : |s| ≤ M) (hy : |y| ≤ 2 * M) (hm : |(interfaceOrbit β).2 s| ≤ 200000) :
    let U := interfaceOrbit β
    (|U.1 y| + |deriv U.1 y| + |U.2 y + Real.sqrt (β : ℝ) * y| +
      |deriv U.2 y + Real.sqrt (β : ℝ)| ≤ 400010 + 16 * M) ∧
    (|1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤ 400010 + 16 * M) := by
  intro U
  have hU : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have signs := (interfaceOrbit_characterization β).2.1
  have hroot : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  have hd (t) : |deriv U.2 t| ≤ 2 := by
    dsimp only [U]
    rw [abs_of_nonpos (signs t).2.2.2.2.2.1.le]
    linarith only [hroot, (signs t).2.2.2.2.1]
  have hlip : |U.2 y - U.2 s| ≤ 2 * |y - s| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ : t ∈ (univ : Set ℝ)) => hU.2.1.differentiable (by decide) t)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hd t)
      convex_univ (mem_univ s) (mem_univ y)
    simpa only [Real.norm_eq_abs] using h
  have hg : |U.2 y| ≤ 200000 + 6 * M := by
    have hms : |U.2 s| ≤ 200000 := hm
    linarith only [hlip, hms, abs_sub_abs_le_abs_sub (U.2 y) (U.2 s),
      abs_sub y s, hs, hy]
  have hφ : |U.1 y| ≤ 1 := (abs_of_pos (signs y).1).le.trans (signs y).2.1.le
  have hv : |deriv U.1 y| ≤ |U.2 y| + 2 := scalar_velocity β y
  have hx : |Real.sqrt (β : ℝ)| ≤ 2 := by
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · have hb := abs_add_le (U.2 y) (Real.sqrt (β : ℝ) * y)
    rw [abs_mul] at hb
    linarith only [hφ, hg, hv, hd y, hx, hy, hb, abs_add_le (deriv U.2 y) (Real.sqrt (β : ℝ)),
      mul_le_mul_of_nonneg_right hx (abs_nonneg y)]
  · have hδ := abs_sub (1 : ℝ) (U.1 y)
    rw [abs_one] at hδ
    linarith only [hδ, hφ, hg, hv, hd y, hy, abs_nonneg y]

/-- Transfer the left midpoint estimate and right half-height comparison
to the canonical coordinate, with constants uniform over the compact set. -/
theorem transferred_bounds (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K) (hmK : ContinuousOn m K)
    {b d A : ℝ} (hb : 0 < b) (hlo : ∀ β ∈ K, b ≤ (β : ℝ)) (hd : 0 < d) (hA : 0 < A)
    (hl : ∀ β ∈ K, ∀ t : ℝ, t ≤ 0 →
      let U := interfaceOrbit β
      |U.1 (t + m β)| + |U.2 (t + m β) + Real.sqrt (β : ℝ) * (t + m β)| ≤
        A * Real.exp (-d * t ^ 2)) :
    ∃ cL CL cR CR : ℝ, 0 < cL ∧ 0 < CL ∧ 0 < cR ∧ 0 < CR ∧ ∀ β ∈ K,
      let U := interfaceOrbit β
      (∀ y : ℝ, y ≤ -1 →
        |U.1 y| + |deriv U.1 y| + |U.2 y + Real.sqrt (β : ℝ) * y| +
          |deriv U.2 y + Real.sqrt (β : ℝ)| ≤ CL * Real.exp (-cL * y ^ 2)) ∧
      (∀ y : ℝ, 1 ≤ y →
        |1 - U.1 y| + |U.2 y| + |deriv U.1 y| + |deriv U.2 y| ≤
          CR * Real.exp (-cR * y)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hmK
  let M := |C| + 1
  let B := 400010 + 16 * M
  let c := d / 4
  let q := Real.sqrt (b / 8)
  let L := max A (B * Real.exp (c * (2 * M) ^ 2))
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg C)
  have hB : 200000 ≤ B := by dsimp only [B]; linarith only [hM]
  have hB0 : 0 < B := by linarith only [hB]
  have hc : 0 < c := by dsimp only [c]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  refine ⟨c, L, q, B * Real.exp (q * M), hc, hL, hq, mul_pos hB0 (Real.exp_pos _), ?_⟩
  intro β hβ U
  have hU : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hs : |m β| + 1 ≤ M := by
    have hh := hC β hβ
    rw [Real.norm_eq_abs] at hh
    exact add_le_add_left (hh.trans (le_abs_self C)) 1
  have hsM : |m β| ≤ M := by linarith only [hs]
  have hsm := (abs_le.mp hsM).2
  have htail := InterfaceRightTailBounds.right_tail_bound_of_halfheight hb
    (hlo β hβ) hU (hm β)
  have hmid : |U.2 (m β)| ≤ 200000 := by
    have ht := htail (m β) le_rfl
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at ht
    linarith only [ht, abs_nonneg (1 - U.1 (m β)),
      abs_nonneg (deriv U.1 (m β)), abs_nonneg (deriv U.2 (m β))]
  constructor
  · intro y hy
    by_cases hfar : y ≤ -(2 * M)
    · have hy₂ : y ≤ -2 := by linarith only [hfar, hM]
      have ht : y + 1 - m β ≤ y / 2 := by
        linarith only [hs, neg_le_abs (m β), hfar]
      have ht₀ : y + 1 - m β ≤ 0 := by linarith only [ht, hy]
      have hval := hl β hβ (y + 1 - m β) ht₀
      dsimp only at hval
      rw [sub_add_cancel] at hval
      have hsq : y ^ 2 / 4 ≤ (y + 1 - m β) ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
          (show 0 ≤ -(y + 1 - m β) - y / 2 by linarith only [ht₀, hy])]
      have he : Real.exp (-d * (y + 1 - m β) ^ 2) ≤ Real.exp (-c * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        dsimp only [c]
        linarith only [mul_le_mul_of_nonneg_left hsq hd.le]
      exact (left_step β hy₂).trans (hval.trans
        (mul_le_mul (le_max_left _ _) he (Real.exp_pos _).le hL.le))
    · have hyM : |y| ≤ 2 * M := by
        rw [abs_of_neg (by linarith only [hy] : y < 0)]
        linarith only [lt_of_not_ge hfar]
      have hsq : y ^ 2 ≤ (2 * M) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hyM 2
      have he : 1 ≤ Real.exp (c * (2 * M) ^ 2) * Real.exp (-c * y ^ 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hsq hc.le]
      apply (strip_bounds β hsM hyM hmid).1.trans
      calc
        B ≤ B * (Real.exp (c * (2 * M) ^ 2) * Real.exp (-c * y ^ 2)) :=
          le_mul_of_one_le_right hB0.le he
        _ ≤ L * Real.exp (-c * y ^ 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · intro y hy
    rw [mul_assoc, ← Real.exp_add]
    by_cases hfar : m β ≤ y
    · have he : Real.exp (-q * (y - m β)) ≤ Real.exp (q * M + -q * y) := by
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hsm hq.le]
      exact (htail y hfar).trans (mul_le_mul hB he (Real.exp_pos _).le hB0.le)
    · have hyM : y ≤ M := (lt_of_not_ge hfar).le.trans hsm
      have ha : |y| ≤ 2 * M := by
        rw [abs_of_pos (by linarith only [hy] : 0 < y)]
        linarith only [hyM, hM]
      apply (strip_bounds β hsM ha hmid).2.trans
      apply le_mul_of_one_le_right hB0.le
      rw [Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hyM hq.le]

end GiantVortex.Midpoint

end
