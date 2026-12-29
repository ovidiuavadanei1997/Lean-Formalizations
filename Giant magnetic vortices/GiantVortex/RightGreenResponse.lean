module

public import GiantVortex.RightGreenIntegrals
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual right-ray Green responses. All response expressions are local
integral lets inside guarded theorems. No public response object or claim
about an off-domain integral is introduced. The forcing is only continuous
on its supplied closed ray. -/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightGreenResponse

private theorem integrableOn_weighted_forcing {r p M Y : ℝ} {f : ℝ → ℝ}
    (hgap : 0 < p - r) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    IntegrableOn (fun s : ℝ => Real.exp (r * s) * f s) (Ici Y) := by
  have he : Continuous (fun s : ℝ => Real.exp (r * s)) := by fun_prop
  have hm : AEStronglyMeasurable (fun s : ℝ => Real.exp (r * s) * f s)
      (volume.restrict (Ici Y)) :=
    (he.continuousOn.mul hCont).aestronglyMeasurable measurableSet_Ici
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-(p - r) * s)) (Ici Y) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -(p - r)) (by linarith) Y)
  have hn : ∀ᵐ s ∂volume.restrict (Ici Y),
      ‖Real.exp (r * s) * f s‖ ≤ ‖M * Real.exp (-(p - r) * s)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)]
    calc
      Real.exp (r * s) * |f s| ≤
          Real.exp (r * s) * (M * Real.exp (-p * s)) :=
        mul_le_mul_of_nonneg_left (hBound s hs) (Real.exp_pos _).le
      _ = M * Real.exp (-(p - r) * s) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  simpa only [IntegrableOn] using (hi.const_mul M).mono hm hn

private theorem hasDerivAt_tail_primitive {g : ℝ → ℝ} {Y x : ℝ}
    (hCont : ContinuousOn g (Ici Y)) (hInt : IntegrableOn g (Ici Y))
    (hx : Y < x) :
    HasDerivAt (fun z : ℝ => ∫ s : ℝ in Ici z, g s) (-g x) x := by
  have hcx : ContinuousAt g x := hCont.continuousAt (Ici_mem_nhds hx)
  have hmx : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hCont.mono Ioi_subset_Ici_self) x hx
  have hd := HasDerivAt.const_sub (∫ s : ℝ in Ici x, g s)
    (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable g volume x x) hmx hcx)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with z hz
  have hs := intervalIntegral.integral_Ici_sub_Ici'
    (hInt.mono_set (Ici_subset_Ici.mpr hx.le))
    (hInt.mono_set (Ici_subset_Ici.mpr hz))
  linarith

private theorem sinh_mul_split {q : ℝ} (hq : 0 < q) (x s v : ℝ) :
    Real.sinh (q * (s - x)) / q * v =
      (Real.exp (-q * x) * (Real.exp (q * s) * v) -
        Real.exp (q * x) * (Real.exp (-q * s) * v)) / (2 * q) := by
  have hm : Real.exp (q * (s - x)) =
      Real.exp (-q * x) * Real.exp (q * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (s - x))) =
      Real.exp (q * x) * Real.exp (-q * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, hm, hp]
  field_simp [ne_of_gt hq]

private theorem cosh_mul_split (q x s v : ℝ) :
    Real.cosh (q * (s - x)) * v =
      (Real.exp (-q * x) * (Real.exp (q * s) * v) +
        Real.exp (q * x) * (Real.exp (-q * s) * v)) / 2 := by
  have hm : Real.exp (q * (s - x)) =
      Real.exp (-q * x) * Real.exp (q * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (s - x))) =
      Real.exp (q * x) * Real.exp (-q * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, hm, hp]
  ring

private theorem response_split {q Y x : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hx : Y ≤ x)
    (hPlus : IntegrableOn (fun s : ℝ => Real.exp (q * s) * f s) (Ici Y))
    (hMinus : IntegrableOn (fun s : ℝ => Real.exp (-q * s) * f s) (Ici Y)) :
    (∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s) =
      (Real.exp (-q * x) * (∫ s : ℝ in Ici x, Real.exp (q * s) * f s) -
        Real.exp (q * x) * (∫ s : ℝ in Ici x, Real.exp (-q * s) * f s)) / (2 * q) := by
  have hp := (hPlus.mono_set (Ici_subset_Ici.mpr hx)).const_mul (Real.exp (-q * x))
  have hm := (hMinus.mono_set (Ici_subset_Ici.mpr hx)).const_mul (Real.exp (q * x))
  simp_rw [sinh_mul_split hq]
  rw [integral_div, integral_sub hp hm, integral_const_mul, integral_const_mul]

private theorem velocity_split {q Y x : ℝ} {f : ℝ → ℝ}
    (hx : Y ≤ x)
    (hPlus : IntegrableOn (fun s : ℝ => Real.exp (q * s) * f s) (Ici Y))
    (hMinus : IntegrableOn (fun s : ℝ => Real.exp (-q * s) * f s) (Ici Y)) :
    -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s) =
      -((Real.exp (-q * x) * (∫ s : ℝ in Ici x, Real.exp (q * s) * f s) +
        Real.exp (q * x) * (∫ s : ℝ in Ici x, Real.exp (-q * s) * f s)) / 2) := by
  have hp := (hPlus.mono_set (Ici_subset_Ici.mpr hx)).const_mul (Real.exp (-q * x))
  have hm := (hMinus.mono_set (Ici_subset_Ici.mpr hx)).const_mul (Real.exp (q * x))
  congr 1
  simp_rw [cosh_mul_split]
  rw [integral_div, integral_add hp hm, integral_const_mul, integral_const_mul]

/-- Both actual convolutions converge on the closed ray, with quantitative
value, velocity and curvature-jet estimates derived from the forcing bound. -/
theorem right_response_bounds {q p M Y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    let R : ℝ → ℝ := fun x =>
      ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s
    let V : ℝ → ℝ := fun x =>
      -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)
    ∀ x : ℝ, Y ≤ x →
      IntegrableOn (fun s : ℝ => Real.sinh (q * (s - x)) / q * f s) (Ici x) ∧
      IntegrableOn (fun s : ℝ => Real.cosh (q * (s - x)) * f s) (Ici x) ∧
      |R x| ≤ M * Real.exp (-p * x) / (p ^ 2 - q ^ 2) ∧
      |V x| ≤ M * p * Real.exp (-p * x) / (p ^ 2 - q ^ 2) ∧
      |q ^ 2 * R x + f x| ≤ M * p ^ 2 * Real.exp (-p * x) / (p ^ 2 - q ^ 2) := by
  dsimp only
  intro x hx
  have hm : AEStronglyMeasurable f (volume.restrict (Ici x)) :=
    (hCont.mono (Ici_subset_Ici.mpr hx)).aestronglyMeasurable measurableSet_Ici
  have hb : ∀ s ∈ Ici x, |f s| ≤ M * Real.exp (-p * s) :=
    fun s hs => hBound s (le_trans hx hs)
  have hiR := RightGreen.integrableOn_sinh_mul_of_bound hq hqp hM hm hb
  have hiV := RightGreen.integrableOn_cosh_mul_of_bound hq hqp hM hm hb
  have hR := RightGreen.abs_integral_sinh_mul_le hq hqp hM hm hb
  have hV := RightGreen.abs_integral_cosh_mul_le hq hqp hM hm hb
  refine ⟨hiR, hiV, hR, ?_, ?_⟩
  · simpa only [abs_neg] using hV
  · have hpos : 0 < (p - q) * (p + q) := mul_pos (sub_pos.mpr hqp) (by linarith)
    have hd : p ^ 2 - q ^ 2 ≠ 0 := ne_of_gt (by nlinarith only [hpos])
    calc
      |q ^ 2 * (∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s) + f x| ≤
          q ^ 2 * |∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s| + |f x| := by
        have ht := abs_add_le
          (q ^ 2 * (∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s)) (f x)
        rw [abs_mul, abs_of_nonneg (sq_nonneg q)] at ht
        exact ht
      _ ≤ q ^ 2 * (M * Real.exp (-p * x) / (p ^ 2 - q ^ 2)) +
          M * Real.exp (-p * x) :=
        add_le_add (mul_le_mul_of_nonneg_left hR (sq_nonneg q)) (hBound x hx)
      _ = M * p ^ 2 * Real.exp (-p * x) / (p ^ 2 - q ^ 2) := by
        field_simp [hd]
        ring

/-- Actual primitive FTC gives R'=V=-cosh convolution and V'=q²R+f at
strictly interior points. No derivative of the forcing is assumed. -/
theorem right_response_differential {q p M Y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    let R : ℝ → ℝ := fun x =>
      ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s
    let V : ℝ → ℝ := fun x =>
      -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)
    ∀ x : ℝ, Y < x →
      HasDerivAt R (V x) x ∧ HasDerivAt V (q ^ 2 * R x + f x) x := by
  dsimp only
  intro x hx
  let Pplus : ℝ → ℝ := fun z => ∫ s : ℝ in Ici z, Real.exp (q * s) * f s
  let Pminus : ℝ → ℝ := fun z => ∫ s : ℝ in Ici z, Real.exp (-q * s) * f s
  have hplus := integrableOn_weighted_forcing (r := q) (sub_pos.mpr hqp) hM hCont hBound
  have hminus := integrableOn_weighted_forcing (r := -q)
    (by linarith : 0 < p - -q) hM hCont hBound
  have hep : Continuous (fun z : ℝ => Real.exp (q * z)) := by fun_prop
  have hem : Continuous (fun z : ℝ => Real.exp (-q * z)) := by fun_prop
  have hPp : HasDerivAt Pplus (-(Real.exp (q * x) * f x)) x :=
    hasDerivAt_tail_primitive (hep.continuousOn.mul hCont) hplus hx
  have hPm : HasDerivAt Pminus (-(Real.exp (-q * x) * f x)) x :=
    hasDerivAt_tail_primitive (hem.continuousOn.mul hCont) hminus hx
  have hEp : HasDerivAt (fun z : ℝ => Real.exp (q * z)) (Real.exp (q * x) * q) x := by
    simpa using ((hasDerivAt_id x).const_mul q).exp
  have hEm : HasDerivAt (fun z : ℝ => Real.exp (-q * z)) (Real.exp (-q * x) * -q) x := by
    simpa using ((hasDerivAt_id x).const_mul (-q)).exp
  have hRloc :
      (fun z : ℝ => ∫ s : ℝ in Ici z, Real.sinh (q * (s - z)) / q * f s) =ᶠ[𝓝 x]
        (fun z => (Real.exp (-q * z) * Pplus z - Real.exp (q * z) * Pminus z) / (2 * q)) := by
    filter_upwards [Ici_mem_nhds hx] with z hz
    exact response_split hq hz hplus hminus
  have hVloc :
      (fun z : ℝ => -(∫ s : ℝ in Ici z, Real.cosh (q * (s - z)) * f s)) =ᶠ[𝓝 x]
        (fun z => -((Real.exp (-q * z) * Pplus z + Real.exp (q * z) * Pminus z) / 2)) := by
    filter_upwards [Ici_mem_nhds hx] with z hz
    exact velocity_split hz hplus hminus
  have hRp : HasDerivAt
      (fun z => (Real.exp (-q * z) * Pplus z - Real.exp (q * z) * Pminus z) / (2 * q))
      (-((Real.exp (-q * x) * Pplus x + Real.exp (q * x) * Pminus x) / 2)) x := by
    convert ((hEm.mul hPp).sub (hEp.mul hPm)).div_const (2 * q) using 1
    field_simp [ne_of_gt hq]
    ring
  have hVp : HasDerivAt
      (fun z => -((Real.exp (-q * z) * Pplus z + Real.exp (q * z) * Pminus z) / 2))
      (q ^ 2 * ((Real.exp (-q * x) * Pplus x - Real.exp (q * x) * Pminus x) / (2 * q)) +
        (Real.exp (-q * x) * Real.exp (q * x)) * f x) x := by
    convert (((hEm.mul hPp).add (hEp.mul hPm)).div_const 2).neg using 1
    field_simp [ne_of_gt hq]
    ring
  have hprod : Real.exp (-q * x) * Real.exp (q * x) = 1 := by
    rw [← Real.exp_add]
    have hz : -q * x + q * x = 0 := by ring
    rw [hz, Real.exp_zero]
  have hR := hRp.congr_of_eventuallyEq hRloc
  have hV := hVp.congr_of_eventuallyEq hVloc
  dsimp only [Pplus, Pminus] at hR hV
  rw [← velocity_split hx.le hplus hminus] at hR
  rw [hprod, one_mul, ← response_split hq hx.le hplus hminus] at hV
  exact ⟨hR, hV⟩

/-- The actual response, velocity and curvature expression have continuous
closed-ray jets, including at the cutoff, without asserting a cutoff total derivative. -/
theorem right_response_endpoint_jets {q p M Y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    let R : ℝ → ℝ := fun x =>
      ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s
    let V : ℝ → ℝ := fun x =>
      -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)
    ContinuousOn R (Ici Y) ∧ ContinuousOn V (Ici Y) ∧
      ContinuousOn (fun x => q ^ 2 * R x + f x) (Ici Y) := by
  dsimp only
  have hplus := integrableOn_weighted_forcing (r := q) (sub_pos.mpr hqp) hM hCont hBound
  have hminus := integrableOn_weighted_forcing (r := -q)
    (by linarith : 0 < p - -q) hM hCont hBound
  have hpc := hplus.continuousOn_Ici_primitive_Ici
  have hmc := hminus.continuousOn_Ici_primitive_Ici
  have hep : ContinuousOn (fun z : ℝ => Real.exp (q * z)) (Ici Y) := by fun_prop
  have hem : ContinuousOn (fun z : ℝ => Real.exp (-q * z)) (Ici Y) := by fun_prop
  have hR : ContinuousOn
      (fun x : ℝ => ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s) (Ici Y) :=
    (((hem.mul hpc).sub (hep.mul hmc)).div_const (2 * q)).congr
      (fun x hx => response_split hq hx hplus hminus)
  have hV : ContinuousOn
      (fun x : ℝ => -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)) (Ici Y) :=
    (((hem.mul hpc).add (hep.mul hmc)).div_const 2).neg.congr
      (fun x hx => velocity_split hx hplus hminus)
  exact ⟨hR, hV, (continuousOn_const.mul hR).add hCont⟩

/-- The literal convergent Green response is C2 on the open right ray under
only continuous forcing on the closed ray. -/
theorem right_response_contDiffOn_two {q p M Y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    ContDiffOn ℝ 2
      (fun x : ℝ => ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s) (Ioi Y) := by
  let R : ℝ → ℝ := fun x => ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s
  let V : ℝ → ℝ := fun x => -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)
  have hd : ∀ x : ℝ, Y < x → HasDerivAt R (V x) x ∧
      HasDerivAt V (q ^ 2 * R x + f x) x :=
    right_response_differential hq hqp hM hCont hBound
  have hc : ContinuousOn R (Ici Y) ∧ ContinuousOn V (Ici Y) ∧
      ContinuousOn (fun x => q ^ 2 * R x + f x) (Ici Y) :=
    right_response_endpoint_jets hq hqp hM hCont hBound
  have hRd : DifferentiableOn ℝ R (Ioi Y) :=
    fun x hx => (hd x hx).1.differentiableAt.differentiableWithinAt
  have hVd : DifferentiableOn ℝ V (Ioi Y) :=
    fun x hx => (hd x hx).2.differentiableAt.differentiableWithinAt
  have hVdc : ContinuousOn (deriv V) (Ioi Y) :=
    (hc.2.2.mono Ioi_subset_Ici_self).congr (fun x hx => (hd x hx).2.deriv)
  have hVone : ContDiffOn ℝ 1 V (Ioi Y) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hVd, by norm_num, contDiffOn_zero.mpr hVdc⟩
  have hRderiv : ContDiffOn ℝ 1 (deriv R) (Ioi Y) :=
    hVone.congr (fun x hx => (hd x hx).1.deriv)
  change ContDiffOn ℝ 2 R (Ioi Y)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hRd, by norm_num, hRderiv⟩

/-- The actual ordinary second derivative satisfies the forced equation on
the open ray. Equality of first derivatives is used only locally there. -/
theorem right_response_ode {q p M Y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hCont : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-p * s)) :
    ∀ x : ℝ, Y < x →
      deriv (deriv (fun z : ℝ =>
        ∫ s : ℝ in Ici z, Real.sinh (q * (s - z)) / q * f s)) x =
        q ^ 2 * (∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s) + f x := by
  let R : ℝ → ℝ := fun x => ∫ s : ℝ in Ici x, Real.sinh (q * (s - x)) / q * f s
  let V : ℝ → ℝ := fun x => -(∫ s : ℝ in Ici x, Real.cosh (q * (s - x)) * f s)
  have hd : ∀ x : ℝ, Y < x → HasDerivAt R (V x) x ∧
      HasDerivAt V (q ^ 2 * R x + f x) x :=
    right_response_differential hq hqp hM hCont hBound
  intro x hx
  have he : deriv R =ᶠ[𝓝 x] V := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hd z hz).1.deriv
  exact ((hd x hx).2.congr_of_eventuallyEq he).deriv

end GiantVortex.RightGreenResponse

end
