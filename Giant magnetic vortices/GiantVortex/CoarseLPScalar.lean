module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary coarse LP scalar convolutions with actual convergence and calculus.
All original forcing hypotheses concern only its actual closed right ray.
Responses occur as guarded integral lets; no off-ray physical object is defined.
There is no separation assumption between a positive kernel rate and gamma. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.CoarseLPScalar

private theorem exp_tail_integrable {r : ℝ} (hr : 0 < r) (y : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-r * s)) (Ici y) := by
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (a := -r) (by linarith) y)

private theorem exp_tail_integral {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ s : ℝ in Ici y, Real.exp (-r * s)) = Real.exp (-r * y) / r := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -r < 0)]
  simp

private theorem stable_kernel_integral {a : ℝ} (ha : 0 < a) (Y y : ℝ) :
    (∫ s in Y..y, Real.exp (-a * (y - s))) =
      (1 - Real.exp (-a * (y - Y))) / a := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-a * (y - t)) / a)
      (Real.exp (-a * (y - s))) s := by
    have hlin : HasDerivAt (fun t : ℝ => -a * (y - t)) a s := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, neg_neg, mul_one] using
        (((hasDerivAt_const s y).sub (hasDerivAt_id s)).const_mul (-a))
    convert hlin.exp.div_const a using 1
    field_simp [ne_of_gt ha]
  have hc : Continuous (fun s : ℝ => Real.exp (-a * (y - s))) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable Y y)
  simpa only [sub_self, mul_zero, Real.exp_zero, sub_div] using hi

private theorem stable_split (a Y y : ℝ) (f : ℝ → ℝ) :
    (∫ s in Y..y, Real.exp (-a * (y - s)) * f s) =
      Real.exp (-a * y) * (∫ s in Y..y, Real.exp (a * s) * f s) := by
  have he (s : ℝ) : Real.exp (-a * (y - s)) =
      Real.exp (-a * y) * Real.exp (a * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, mul_assoc]
  rw [intervalIntegral.integral_const_mul]

private theorem unstable_split (b y : ℝ) (f : ℝ → ℝ) :
    -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s) =
      -(Real.exp (b * y) * (∫ s : ℝ in Ici y, Real.exp (-b * s) * f s)) := by
  have he (s : ℝ) : Real.exp (-b * (s - y)) =
      Real.exp (b * y) * Real.exp (-b * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, mul_assoc]
  rw [integral_const_mul]

private theorem weighted_forcing_integrable {r γ M Y : ℝ} {f : ℝ → ℝ}
    (hgap : 0 < γ - r) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hb : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    IntegrableOn (fun s : ℝ => Real.exp (r * s) * f s) (Ici Y) := by
  have he : Continuous (fun s : ℝ => Real.exp (r * s)) := by fun_prop
  have hm : AEStronglyMeasurable (fun s : ℝ => Real.exp (r * s) * f s)
      (volume.restrict (Ici Y)) :=
    (he.continuousOn.mul hf).aestronglyMeasurable measurableSet_Ici
  have hdom := (exp_tail_integrable hgap Y).const_mul M
  have hn : ∀ᵐ s ∂volume.restrict (Ici Y),
      ‖Real.exp (r * s) * f s‖ ≤ ‖M * Real.exp (-(γ - r) * s)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)]
    calc
      Real.exp (r * s) * |f s| ≤ Real.exp (r * s) * (M * Real.exp (-γ * s)) :=
        mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
      _ = M * Real.exp (-(γ - r) * s) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  simpa only [IntegrableOn] using hdom.mono hm hn

private theorem tail_primitive_derivative {g : ℝ → ℝ} {Y x : ℝ}
    (hc : ContinuousOn g (Ici Y)) (hi : IntegrableOn g (Ici Y)) (hx : Y < x) :
    HasDerivAt (fun z : ℝ => ∫ s : ℝ in Ici z, g s) (-g x) x := by
  have hcx := hc.continuousAt (Ici_mem_nhds hx)
  have hm : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hc.mono Ioi_subset_Ici_self) x hx
  have hd := HasDerivAt.const_sub (∫ s : ℝ in Ici x, g s)
    (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable g volume x x) hm hcx)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with z hz
  have hs := intervalIntegral.integral_Ici_sub_Ici'
    (hi.mono_set (Ici_subset_Ici.mpr hx.le))
    (hi.mono_set (Ici_subset_Ici.mpr hz))
  linarith

private theorem stable_regular (a Y : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici Y)) :
    let S : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (-a * (y - s)) * f s
    ContinuousOn S (Ici Y) ∧
      ∀ x : ℝ, Y < x → HasDerivAt S (-a * S x + f x) x := by
  dsimp only
  let S : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (-a * (y - s)) * f s
  let g : ℝ → ℝ := fun s => f (max Y s)
  have hg : Continuous g := hf.comp_continuous
    (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  have hgf (s : ℝ) (hs : Y ≤ s) : g s = f s := by simp only [g, max_eq_right hs]
  let P : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (a * s) * g s
  have hI : Continuous (fun s : ℝ => Real.exp (a * s) * g s) := by fun_prop
  have hP (x : ℝ) : HasDerivAt P (Real.exp (a * x) * g x) x :=
    (hI.integral_hasStrictDerivAt Y x).hasDerivAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  have heq (y : ℝ) (hy : Y ≤ y) : S y = Real.exp (-a * y) * P y := by
    rw [show S y = _ from stable_split a Y y f]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hy] at hs
    change Real.exp (a * s) * f s = Real.exp (a * s) * g s
    rw [hgf s hs.1]
  have he : Continuous (fun y : ℝ => Real.exp (-a * y)) := by fun_prop
  refine ⟨(he.mul hPc).continuousOn.congr (fun y hy => heq y hy), ?_⟩
  intro x hx
  have hE : HasDerivAt (fun y : ℝ => Real.exp (-a * y))
      (Real.exp (-a * x) * (-a)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-a)).exp
  have hd := hE.mul (hP x)
  have hprod : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add]
    have hz : -a * x + a * x = 0 := by ring
    rw [hz, Real.exp_zero]
  have hval : Real.exp (-a * x) * (-a) * P x +
      Real.exp (-a * x) * (Real.exp (a * x) * g x) = -a * S x + f x := by
    rw [hgf x hx.le, heq x hx.le]
    calc
      _ = -a * (Real.exp (-a * x) * P x) +
          (Real.exp (-a * x) * Real.exp (a * x)) * f x := by ring
      _ = _ := by rw [hprod, one_mul]
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with y hy
  exact heq y hy

private theorem unstable_regular {b γ M Y : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    let U : ℝ → ℝ := fun y => -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)
    ContinuousOn U (Ici Y) ∧
      ∀ x : ℝ, Y < x → HasDerivAt U (b * U x + f x) x := by
  dsimp only
  let U : ℝ → ℝ := fun y => -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)
  let P : ℝ → ℝ := fun y => ∫ s : ℝ in Ici y, Real.exp (-b * s) * f s
  have hi := weighted_forcing_integrable (r := -b) (by linarith : 0 < γ - -b)
    hM hf hBound
  have hPc : ContinuousOn P (Ici Y) := hi.continuousOn_Ici_primitive_Ici
  have hE : Continuous (fun y : ℝ => Real.exp (b * y)) := by fun_prop
  have hEq (y : ℝ) : U y = -(Real.exp (b * y) * P y) := unstable_split b y f
  refine ⟨(hE.continuousOn.mul hPc).neg.congr (fun y _ => hEq y), ?_⟩
  intro x hx
  have he : Continuous (fun s : ℝ => Real.exp (-b * s)) := by fun_prop
  have hP : HasDerivAt P (-(Real.exp (-b * x) * f x)) x :=
    tail_primitive_derivative (he.continuousOn.mul hf) hi hx
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (b * y))
      (Real.exp (b * x) * b) x := by
    simpa using ((hasDerivAt_id x).const_mul b).exp
  have hd := (hExp.mul hP).neg
  have hprod : Real.exp (b * x) * Real.exp (-b * x) = 1 := by
    rw [← Real.exp_add]
    have hz : b * x + -b * x = 0 := by ring
    rw [hz, Real.exp_zero]
  have hval : -(Real.exp (b * x) * b * P x +
      Real.exp (b * x) * -(Real.exp (-b * x) * f x)) = b * U x + f x := by
    rw [hEq]
    calc
      _ = b * -(Real.exp (b * x) * P x) +
          (Real.exp (b * x) * Real.exp (-b * x)) * f x := by ring
      _ = _ := by rw [hprod, one_mul]
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall hEq

/-- The stable finite response has actual convergence and a uniform bound
on the whole supplied closed ray, without a relation between a and gamma. -/
theorem stable_response_bounds {a γ M Y : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    let S : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (-a * (y - s)) * f s
    ∀ y : ℝ, Y ≤ y →
      IntervalIntegrable (fun s => Real.exp (-a * (y - s)) * f s) volume Y y ∧
      |S y| ≤ M * Real.exp (-γ * Y) / a := by
  dsimp only
  intro y hy
  have hk : Continuous (fun s : ℝ => Real.exp (-a * (y - s))) := by fun_prop
  have hsub : Icc Y y ⊆ Ici Y := fun _ hs => hs.1
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (-a * (y - s)) * f s) volume Y y :=
    ContinuousOn.intervalIntegrable_of_Icc hy (hk.continuousOn.mul (hf.mono hsub))
  refine ⟨hi, ?_⟩
  have hdom : Continuous (fun s : ℝ => M * Real.exp (-γ * Y) * Real.exp (-a * (y - s))) := by fun_prop
  have hpoint (s : ℝ) (hs : s ∈ Icc Y y) :
      ‖Real.exp (-a * (y - s)) * f s‖ ≤
        M * Real.exp (-γ * Y) * Real.exp (-a * (y - s)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdec : Real.exp (-γ * s) ≤ Real.exp (-γ * Y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.1 (neg_nonpos.mpr hγ.le))
    calc
      Real.exp (-a * (y - s)) * |f s| ≤
          Real.exp (-a * (y - s)) * (M * Real.exp (-γ * Y)) :=
        mul_le_mul_of_nonneg_left
          ((hBound s hs.1).trans (mul_le_mul_of_nonneg_left hdec hM)) (Real.exp_pos _).le
      _ = _ := by ring
  have hmono := intervalIntegral.integral_mono_on hy hi.norm (hdom.intervalIntegrable Y y) hpoint
  have hkBound : (∫ s in Y..y, Real.exp (-a * (y - s))) ≤ 1 / a := by
    rw [stable_kernel_integral ha]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * (y - Y))]) ha.le
  calc
    |∫ s in Y..y, Real.exp (-a * (y - s)) * f s| =
        ‖∫ s in Y..y, Real.exp (-a * (y - s)) * f s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Y..y, ‖Real.exp (-a * (y - s)) * f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy
    _ ≤ ∫ s in Y..y, M * Real.exp (-γ * Y) * Real.exp (-a * (y - s)) := hmono
    _ = (M * Real.exp (-γ * Y)) * (∫ s in Y..y, Real.exp (-a * (y - s))) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (M * Real.exp (-γ * Y)) * (1 / a) :=
      mul_le_mul_of_nonneg_left hkBound (mul_nonneg hM (Real.exp_pos _).le)
    _ = M * Real.exp (-γ * Y) / a := by ring

/-- The negative unstable tail is genuinely absolutely integrable and its
actual rate is b+gamma; no integrability or response bound is supplied. -/
theorem unstable_response_bounds {b γ M Y : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    let U : ℝ → ℝ := fun y => -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)
    ∀ y : ℝ, Y ≤ y →
      IntegrableOn (fun s : ℝ => Real.exp (-b * (s - y)) * f s) (Ici y) ∧
      |U y| ≤ M * Real.exp (-γ * y) / (b + γ) := by
  dsimp only
  intro y hy
  have hg := weighted_forcing_integrable (r := -b) (by linarith : 0 < γ - -b)
    hM hf hBound
  have he (s : ℝ) : Real.exp (-b * (s - y)) = Real.exp (b * y) * Real.exp (-b * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-b * (s - y)) * f s) (Ici y) := by
    simpa only [IntegrableOn, he, mul_assoc] using
      (hg.mono_set (Ici_subset_Ici.mpr hy)).const_mul (Real.exp (b * y))
  have hrate : 0 < b + γ := add_pos hb hγ
  have hdom := (exp_tail_integrable hrate y).const_mul (M * Real.exp (b * y))
  have hpoint (s : ℝ) (hs : s ∈ Ici y) :
      ‖Real.exp (-b * (s - y)) * f s‖ ≤
        M * Real.exp (b * y) * Real.exp (-(b + γ) * s) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-b * (s - y)) * |f s| ≤
          Real.exp (-b * (s - y)) * (M * Real.exp (-γ * s)) :=
        mul_le_mul_of_nonneg_left (hBound s (hy.trans hs)) (Real.exp_pos _).le
      _ = _ := by
        rw [he]
        have hprod : Real.exp (-b * s) * Real.exp (-γ * s) =
            Real.exp (-(b + γ) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          _ = M * Real.exp (b * y) * (Real.exp (-b * s) * Real.exp (-γ * s)) := by ring
          _ = _ := by rw [hprod]
  refine ⟨hi, ?_⟩
  have hprod : Real.exp (b * y) * Real.exp (-(b + γ) * y) = Real.exp (-γ * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |-(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)| =
        ‖∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s‖ := by rw [abs_neg, Real.norm_eq_abs]
    _ ≤ ∫ s : ℝ in Ici y, ‖Real.exp (-b * (s - y)) * f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ in Ici y, M * Real.exp (b * y) * Real.exp (-(b + γ) * s) :=
      setIntegral_mono_on hi.norm hdom measurableSet_Ici hpoint
    _ = M * Real.exp (-γ * y) / (b + γ) := by
      rw [integral_const_mul, exp_tail_integral hrate]
      rw [← mul_div_assoc, mul_assoc, hprod]

/-- Both actual responses are continuous through the supplied cutoff, and
the finite stable response vanishes there. No cutoff total derivative is claimed. -/
theorem responses_continuousOn {a b γ M Y : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    let S : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (-a * (y - s)) * f s
    let U : ℝ → ℝ := fun y => -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)
    ContinuousOn S (Ici Y) ∧ ContinuousOn U (Ici Y) ∧ S Y = 0 := by
  dsimp only
  exact ⟨(stable_regular a Y f hf).1, (unstable_regular hb hγ hM hf hBound).1,
    by simp only [intervalIntegral.integral_same]⟩

/-- Actual first-order convolution identities hold strictly inside the ray
with no forcing derivative, convergence or derivative-limit premise. -/
theorem responses_hasDerivAt {a b γ M Y : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hM : 0 ≤ M) (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-γ * s)) :
    let S : ℝ → ℝ := fun y => ∫ s in Y..y, Real.exp (-a * (y - s)) * f s
    let U : ℝ → ℝ := fun y => -(∫ s : ℝ in Ici y, Real.exp (-b * (s - y)) * f s)
    ∀ x : ℝ, Y < x → HasDerivAt S (-a * S x + f x) x ∧
      HasDerivAt U (b * U x + f x) x := by
  dsimp only
  intro x hx
  exact ⟨(stable_regular a Y f hf).2 x hx,
    (unstable_regular hb hγ hM hf hBound).2 x hx⟩

end GiantVortex.CoarseLPScalar

end
