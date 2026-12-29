module

public import GiantVortex.CoarseLPScalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual scalar midpoint and upper-tail estimates for coarse LP parameter
continuity. No rate separation beyond a positive common lower margin is used. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.CoarseLPParameterTails

private theorem decay_integrable {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-γ * s)) (Ici a) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (a := -γ) (by linarith) a)

private theorem decay_integral {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    (∫ s : ℝ in Ici a, Real.exp (-γ * s)) = Real.exp (-γ * a) / γ := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -γ < 0)]
  simp

/-- The genuine finite decaying-exponential integral is at most its tail mass. -/
theorem integral_decay_finite_le {γ a b : ℝ} (hγ : 0 < γ) (_hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-γ * s)) volume a b ∧
      (∫ s in a..b, Real.exp (-γ * s)) ≤ Real.exp (-γ * a) / γ := by
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (-γ * s)) volume a b :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (-γ * s))).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_Ici_sub_Ici'
    (decay_integrable hγ a) (decay_integrable hγ b)
  rw [decay_integral hγ a, decay_integral hγ b] at hFTC
  have hb : 0 ≤ Real.exp (-γ * b) / γ := div_nonneg (Real.exp_pos _).le hγ.le
  exact ⟨hi, by linarith only [hFTC, hb]⟩

/-- Exact bounded finite stable kernel, including singleton intervals and
without a rate difference in a denominator. -/
theorem integral_stable_kernel {δ a y : ℝ} (hδ : 0 < δ) (hay : a ≤ y) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-δ * (y - s))) volume a y ∧
      (∫ s in a..y, Real.exp (-δ * (y - s))) =
        (1 - Real.exp (-δ * (y - a))) / δ ∧
      (∫ s in a..y, Real.exp (-δ * (y - s))) ≤ 1 / δ := by
  have hc : Continuous (fun s : ℝ => Real.exp (-δ * (y - s))) := by fun_prop
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (-δ * (y - s))) volume a y :=
    hc.intervalIntegrable a y
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-δ * (y - t)) / δ)
      (Real.exp (-δ * (y - s))) s := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-δ * (y - t)))
        (Real.exp (-δ * (y - s)) * δ) s := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, neg_mul_neg, mul_one] using
        (((hasDerivAt_const s y).sub (hasDerivAt_id s)).const_mul (-δ)).exp
    convert he.div_const δ using 1
    field_simp [ne_of_gt hδ]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hay
    (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-δ * (y - t)) / δ) (Icc a y))
    (fun s _ => hd s) hi
  have heq : (∫ s in a..y, Real.exp (-δ * (y - s))) =
      (1 - Real.exp (-δ * (y - a))) / δ := by
    simpa only [sub_self, mul_zero, Real.exp_zero, sub_div] using hFTC
  refine ⟨hi, heq, ?_⟩
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-δ * (y - a))]) hδ.le

/-- The published midpoint split gives a complete stable output tail.
Continuity produces all actual finite integrability; no such conclusion is
supplied. The two positive rates may coincide and Y may be negative. -/
theorem stable_midpoint_bound {δ a γ M Y y : ℝ} {g : ℝ → ℝ}
    (hδ : 0 < δ) (hda : δ ≤ a) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |g s| ≤ M * Real.exp (-γ * s)) (hy : Y ≤ y) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-a * (y - s)) * g s) volume Y y ∧
      |∫ s in Y..y, Real.exp (-a * (y - s)) * g s| ≤
        (M / γ) * Real.exp (-γ * Y) * Real.exp (-δ * (y - Y) / 2) +
          (M / δ) * Real.exp (-γ * (y + Y) / 2) := by
  let z : ℝ := (y + Y) / 2
  have hYz : Y ≤ z := by dsimp only [z]; linarith
  have hzy : z ≤ y := by dsimp only [z]; linarith
  let f : ℝ → ℝ := fun s => Real.exp (-a * (y - s)) * g s
  have he : Continuous (fun s : ℝ => Real.exp (-a * (y - s))) := by fun_prop
  have hi1 : IntervalIntegrable f volume Y z :=
    ContinuousOn.intervalIntegrable_of_Icc hYz
      (he.continuousOn.mul (hg.mono (fun _ hs => hs.1)))
  have hi2 : IntervalIntegrable f volume z y :=
    ContinuousOn.intervalIntegrable_of_Icc hzy
      (he.continuousOn.mul (hg.mono (fun _ hs => le_trans hYz hs.1)))
  have hFirst : |∫ s in Y..z, f s| ≤
      (M / γ) * Real.exp (-γ * Y) * Real.exp (-δ * (y - Y) / 2) := by
    let B : ℝ := M * Real.exp (-δ * (y - Y) / 2)
    have hBn : 0 ≤ B := mul_nonneg hM (Real.exp_pos _).le
    have hInt : IntervalIntegrable (fun s : ℝ => B * Real.exp (-γ * s)) volume Y z :=
      (by fun_prop : Continuous (fun s : ℝ => B * Real.exp (-γ * s))).intervalIntegrable Y z
    have hPoint (s : ℝ) (hs : s ∈ Ioc Y z) : ‖f s‖ ≤ B * Real.exp (-γ * s) := by
      have hsy : s ≤ y := hs.2.trans hzy
      have hHalf : (y - Y) / 2 ≤ y - s := by
        have hsZ : s ≤ (y + Y) / 2 := hs.2
        linarith
      have h1 := mul_le_mul_of_nonneg_right hda (sub_nonneg.mpr hsy)
      have h2 := mul_le_mul_of_nonneg_left hHalf hδ.le
      have hExp : Real.exp (-a * (y - s)) ≤ Real.exp (-δ * (y - Y) / 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [h1, h2])
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-δ * (y - Y) / 2) * (M * Real.exp (-γ * s)) :=
          mul_le_mul hExp (hBound s hs.1.le) (abs_nonneg _) (Real.exp_pos _).le
        _ = B * Real.exp (-γ * s) := by dsimp only [B]; ring
    have h := intervalIntegral.norm_integral_le_of_norm_le hYz
      (Eventually.of_forall (fun s hs => hPoint s hs)) hInt
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
    calc
      |∫ s in Y..z, f s| ≤ B * (∫ s in Y..z, Real.exp (-γ * s)) := h
      _ ≤ B * (Real.exp (-γ * Y) / γ) :=
        mul_le_mul_of_nonneg_left (integral_decay_finite_le hγ hYz).2 hBn
      _ = _ := by dsimp only [B]; ring
  have hSecond : |∫ s in z..y, f s| ≤ (M / δ) * Real.exp (-γ * (y + Y) / 2) := by
    let B : ℝ := M * Real.exp (-γ * z)
    have hBn : 0 ≤ B := mul_nonneg hM (Real.exp_pos _).le
    have hInt : IntervalIntegrable (fun s : ℝ => B * Real.exp (-δ * (y - s))) volume z y :=
      (by fun_prop : Continuous (fun s : ℝ => B * Real.exp (-δ * (y - s)))).intervalIntegrable z y
    have hPoint (s : ℝ) (hs : s ∈ Ioc z y) : ‖f s‖ ≤ B * Real.exp (-δ * (y - s)) := by
      have h1 := mul_le_mul_of_nonneg_right hda (sub_nonneg.mpr hs.2)
      have hExp : Real.exp (-a * (y - s)) ≤ Real.exp (-δ * (y - s)) :=
        Real.exp_le_exp.mpr (by nlinarith only [h1])
      have hγExp : Real.exp (-γ * s) ≤ Real.exp (-γ * z) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.1.le (neg_nonpos.mpr hγ.le))
      have hgb := (hBound s (le_trans hYz hs.1.le)).trans
        (mul_le_mul_of_nonneg_left hγExp hM)
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-δ * (y - s)) * (M * Real.exp (-γ * z)) :=
          mul_le_mul hExp hgb (abs_nonneg _) (Real.exp_pos _).le
        _ = B * Real.exp (-δ * (y - s)) := by dsimp only [B]; ring
    have h := intervalIntegral.norm_integral_le_of_norm_le hzy
      (Eventually.of_forall (fun s hs => hPoint s hs)) hInt
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
    calc
      |∫ s in z..y, f s| ≤ B * (∫ s in z..y, Real.exp (-δ * (y - s))) := h
      _ ≤ B * (1 / δ) := mul_le_mul_of_nonneg_left (integral_stable_kernel hδ hzy).2.2 hBn
      _ = _ := by
        dsimp only [B, z]
        have hz : -γ * ((y + Y) / 2) = -γ * (y + Y) / 2 := by ring
        rw [hz]
        ring
  refine ⟨hi1.trans hi2, ?_⟩
  change |∫ s in Y..y, f s| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact (abs_add_le _ _).trans (add_le_add hFirst hSecond)

/-- The independent integration cutoff N controls the complete unstable tail
uniformly for output y<=L. Existing scalar convergence is retained explicitly. -/
theorem unstable_truncated_tail_bound {η b γ M Y y L N : ℝ} {g : ℝ → ℝ}
    (hη : 0 < η) (hηb : η ≤ b) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |g s| ≤ M * Real.exp (-γ * s))
    (hy : Y ≤ y) (hyL : y ≤ L) (hLN : L ≤ N) :
    IntegrableOn (fun s : ℝ => Real.exp (-b * (s - y)) * g s) (Ici N) ∧
      |∫ s : ℝ in Ici N, Real.exp (-b * (s - y)) * g s| ≤
        M * Real.exp (η * L) * Real.exp (-(η + γ) * N) / (η + γ) := by
  have hb : 0 < b := lt_of_lt_of_le hη hηb
  have hyN : y ≤ N := hyL.trans hLN
  have hi := ((CoarseLPScalar.unstable_response_bounds hb hγ hM hg hBound y hy).1).mono_set
    (Ici_subset_Ici.mpr hyN)
  have hInt := (decay_integrable (add_pos hη hγ) N).const_mul (M * Real.exp (η * L))
  have hPoint : ∀ s ∈ Ici N, ‖Real.exp (-b * (s - y)) * g s‖ ≤
      (M * Real.exp (η * L)) * Real.exp (-(η + γ) * s) := by
    intro s hs
    have h1 := mul_le_mul_of_nonneg_right hηb (sub_nonneg.mpr (hyN.trans hs))
    have hExp : Real.exp (-b * (s - y)) ≤ Real.exp (-η * (s - y)) :=
      Real.exp_le_exp.mpr (by nlinarith only [h1])
    have hEL : Real.exp (η * y) ≤ Real.exp (η * L) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyL hη.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-η * (s - y)) * (M * Real.exp (-γ * s)) :=
        mul_le_mul hExp (hBound s (hy.trans (hyN.trans hs))) (abs_nonneg _) (Real.exp_pos _).le
      _ = (M * Real.exp (η * y)) * Real.exp (-(η + γ) * s) := by
        have he : Real.exp (-η * (s - y)) * Real.exp (-γ * s) =
            Real.exp (η * y) * Real.exp (-(η + γ) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = M * (Real.exp (-η * (s - y)) * Real.exp (-γ * s)) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEL hM) (Real.exp_pos _).le
  have hn := norm_integral_le_of_norm_le
    (f := fun s : ℝ => Real.exp (-b * (s - y)) * g s) hInt (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact hPoint s hs)
  rw [integral_const_mul, decay_integral (add_pos hη hγ) N, Real.norm_eq_abs] at hn
  exact ⟨hi, by simpa only [mul_div_assoc] using hn⟩

/-- The whole changing homogeneous output has a common tail before any
stable-data radius or parameter neighborhood is chosen. -/
theorem homogeneous_tail_bound {δ a Y L y : ℝ}
    (hδ : 0 < δ) (hda : δ ≤ a) (hYL : Y ≤ L) (hLy : L ≤ y) :
    Real.exp (-a * (y - Y)) ≤ Real.exp (-δ * (L - Y)) := by
  have h1 := mul_le_mul_of_nonneg_right hda (sub_nonneg.mpr (hYL.trans hLy))
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hLy Y) hδ.le
  exact Real.exp_le_exp.mpr (by nlinarith only [h1, h2])

private theorem exp_affine_limit {a c : ℝ} (ha : a < 0) :
    Tendsto (fun y : ℝ => Real.exp (a * y + c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atTop_of_neg ha))

/-- A single spatial cutoff controls the sum of the actual stable midpoint
and full unstable envelopes, before any parameter neighborhood is chosen. -/
theorem exists_output_cutoff {δ η γ C Y ε : ℝ}
    (hδ : 0 < δ) (_hη : 0 < η) (hγ : 0 < γ) (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℝ, Y ≤ L ∧ ∀ y : ℝ, L ≤ y →
      (C / γ) * Real.exp (-γ * Y) * Real.exp (-δ * (y - Y) / 2) +
        (C / δ) * Real.exp (-γ * (y + Y) / 2) +
        C * Real.exp (-γ * y) / (η + γ) < ε := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (-δ * (y - Y) / 2)) atTop (𝓝 0) := by
    have h := exp_affine_limit (c := δ * Y / 2) (by linarith : -δ / 2 < 0)
    convert h using 1
    ext y
    congr 1
    ring
  have h2 : Tendsto (fun y : ℝ => Real.exp (-γ * (y + Y) / 2)) atTop (𝓝 0) := by
    have h := exp_affine_limit (c := -γ * Y / 2) (by linarith : -γ / 2 < 0)
    convert h using 1
    ext y
    congr 1
    ring
  have h3 : Tendsto (fun y : ℝ => Real.exp (-γ * y)) atTop (𝓝 0) := by
    simpa only [add_zero] using exp_affine_limit (c := 0) (neg_neg_of_pos hγ)
  have hlim : Tendsto (fun y : ℝ =>
      (C / γ) * Real.exp (-γ * Y) * Real.exp (-δ * (y - Y) / 2) +
        (C / δ) * Real.exp (-γ * (y + Y) / 2) +
        C * Real.exp (-γ * y) / (η + γ)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_div] using
      ((h1.const_mul ((C / γ) * Real.exp (-γ * Y))).add (h2.const_mul (C / δ))).add
        ((h3.const_mul C).div_const (η + γ))
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  exact ⟨max Y L, le_max_left _ _, fun y hy => hL y ((le_max_right _ _).trans hy)⟩

/-- The changing homogeneous map has its own spatial cutoff; no stable-data
bound or parameter selection is part of the scalar conclusion. -/
theorem exists_homogeneous_cutoff {δ Y ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ L : ℝ, Y ≤ L ∧ ∀ y : ℝ, L ≤ y → Real.exp (-δ * (y - Y)) < ε := by
  have hlim : Tendsto (fun y : ℝ => Real.exp (-δ * (y - Y))) atTop (𝓝 0) := by
    have h := exp_affine_limit (c := δ * Y) (neg_neg_of_pos hδ)
    convert h using 1
    ext y
    congr 1
    ring
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  exact ⟨max Y L, le_max_left _ _, fun y hy => hL y ((le_max_right _ _).trans hy)⟩

end GiantVortex.CoarseLPParameterTails

end
