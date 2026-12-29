module

public import GiantVortex.PrivateWeberModelKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Actual reflected Weber kernel continuity, including the zero diagonal. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.PrivateWeberKernelContinuity

@[expose] noncomputable def positiveDensity (ν r : ℝ) : ℝ :=
  PrivateWeberModelKernel.inverseSquare ν (-r)

@[expose] noncomputable def finitePrimitive (ν X u : ℝ) : ℝ :=
  ∫ r : ℝ in X..u, positiveDensity ν r

theorem positiveDensity_pos (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < positiveDensity ν r :=
  PrivateWeberModelKernel.inverseSquare_pos ν (neg_neg_of_pos hr)

theorem positiveDensity_continuousAt (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (positiveDensity ν) r := by
  exact (PrivateWeberModelKernel.inverseSquare_continuousAt ν (neg_neg_of_pos hr)).comp
    continuousAt_id.neg

theorem positiveDensity_continuousOn (ν : ℝ) :
    ContinuousOn (positiveDensity ν) (Ioi 0) :=
  fun _ hr => (positiveDensity_continuousAt ν hr).continuousWithinAt

theorem positiveDensity_intervalIntegrable (ν : ℝ) {X u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    IntervalIntegrable (positiveDensity ν) volume X u := by
  apply ContinuousOn.intervalIntegrable
  intro r hr
  have hrpos : 0 < r := (lt_min hX hu).trans_le hr.1
  exact (positiveDensity_continuousAt ν hrpos).continuousWithinAt

theorem finitePrimitive_hasDerivAt (ν : ℝ) {X u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    HasDerivAt (finitePrimitive ν X) (positiveDensity ν u) u := by
  exact intervalIntegral.integral_hasDerivAt_right
    (positiveDensity_intervalIntegrable ν hX hu)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (positiveDensity_continuousOn ν) u hu)
    (positiveDensity_continuousAt ν hu)

theorem finitePrimitive_continuousOn (ν : ℝ) {X : ℝ} (hX : 0 < X) :
    ContinuousOn (finitePrimitive ν X) (Ioi 0) :=
  fun _ hu => (finitePrimitive_hasDerivAt ν hX hu).continuousAt.continuousWithinAt

theorem finitePrimitive_difference (ν : ℝ) {X x s : ℝ}
    (hX : 0 < X) (hx : 0 < x) (hs : 0 < s) :
    finitePrimitive ν X s - finitePrimitive ν X x = ∫ r : ℝ in x..s, positiveDensity ν r := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (positiveDensity_intervalIntegrable ν hX hx) (positiveDensity_intervalIntegrable ν hx hs)
  dsimp only [finitePrimitive]
  linarith only [hadd]

theorem finitePrimitive_difference_nonneg (ν : ℝ) {X x s : ℝ}
    (hX : 0 < X) (hx : 0 < x) (hxs : x ≤ s) :
    0 ≤ finitePrimitive ν X s - finitePrimitive ν X x := by
  rw [finitePrimitive_difference ν hX hx (hx.trans_le hxs)]
  apply intervalIntegral.integral_nonneg hxs
  intro r hr
  exact (positiveDensity_pos ν (hx.trans_le hr.1)).le

theorem reflected_finite_integral (ν : ℝ) {x s : ℝ} (hxs : x ≤ s) :
    (∫ r : ℝ in Icc (-s) (-x), PrivateWeberModelKernel.inverseSquare ν r) =
      ∫ r : ℝ in x..s, positiveDensity ν r := by
  change (∫ r : ℝ in Icc (-s) (-x), PrivateWeberModelKernel.inverseSquare ν r) =
    ∫ r : ℝ in x..s, PrivateWeberModelKernel.inverseSquare ν (-r)
  rw [intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_of_le (neg_le_neg hxs), ← integral_Icc_eq_integral_Ioc]

theorem kernel_max_identity (ν : ℝ) {X x s : ℝ}
    (hX : 0 < X) (hx : 0 < x) (hs : 0 < s) :
    PrivateWeberModelKernel.kernel ν (-x) (-s) =
      PrivateWeberModelKernel.weight ν (-s) ^ 2 *
        max (finitePrimitive ν X s - finitePrimitive ν X x) 0 := by
  by_cases hxs : x ≤ s
  · have hnonneg := finitePrimitive_difference_nonneg ν hX hx hxs
    change PrivateWeberModelKernel.weight ν (-s) ^ 2 *
      (∫ r : ℝ in Icc (-s) (-x), PrivateWeberModelKernel.inverseSquare ν r) = _
    rw [reflected_finite_integral ν hxs,
      ← finitePrimitive_difference ν hX hx hs, max_eq_left hnonneg]
  · have hsx : s < x := lt_of_not_ge hxs
    have hnonneg := finitePrimitive_difference_nonneg ν hX hs hsx.le
    have hnonpos : finitePrimitive ν X s - finitePrimitive ν X x ≤ 0 := by
      linarith only [hnonneg]
    simp only [PrivateWeberModelKernel.kernel, Icc_eq_empty_of_lt (neg_lt_neg hsx),
      setIntegral_empty, mul_zero, max_eq_right hnonpos]

theorem finitePrimitive_continuous_ray (ν : ℝ) {X : ℝ} (hX : 0 < X) :
    Continuous (fun u : Ici X => finitePrimitive ν X (u : ℝ)) := by
  have hcont : ContinuousOn (finitePrimitive ν X) (Ici X) :=
    (finitePrimitive_continuousOn ν hX).mono (fun u hu => hX.trans_le hu)
  exact hcont.domRestrict

theorem weight_continuous_ray (ν : ℝ) {X : ℝ} (hX : 0 < X) :
    Continuous (fun u : Ici X => PrivateWeberModelKernel.weight ν (-(u : ℝ))) := by
  have hcont : ContinuousOn (fun u : ℝ => PrivateWeberModelKernel.weight ν (-u)) (Ici X) := by
    intro u hu
    have hu0 : 0 < u := hX.trans_le hu
    exact ((PrivateWeberModelKernel.weight_continuousAt ν (neg_neg_of_pos hu0)).comp
      continuousAt_id.neg).continuousWithinAt
  exact hcont.domRestrict

theorem actual_kernel_joint_continuous (ν : ℝ) {X : ℝ} (hX : 0 < X) :
    Continuous (fun p : Ici X × Ici X =>
      PrivateWeberModelKernel.kernel ν (-(p.1 : ℝ)) (-(p.2 : ℝ))) := by
  have hQ := finitePrimitive_continuous_ray ν hX
  have hW := weight_continuous_ray ν hX
  have hcont : Continuous (fun p : Ici X × Ici X =>
      PrivateWeberModelKernel.weight ν (-(p.2 : ℝ)) ^ 2 *
        max (finitePrimitive ν X (p.2 : ℝ) - finitePrimitive ν X (p.1 : ℝ)) 0) :=
    ((hW.comp continuous_snd).pow 2).mul
      (((hQ.comp continuous_snd).sub (hQ.comp continuous_fst)).max continuous_const)
  apply hcont.congr
  intro p
  exact (kernel_max_identity ν hX (hX.trans_le p.1.property) (hX.trans_le p.2.property)).symm

end GiantVortex.PrivateWeberKernelContinuity

end
