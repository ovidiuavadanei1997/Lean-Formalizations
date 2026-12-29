module

public import GiantVortex.PrivateWeberModelKernel
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Positive-domain calculus of the actual reflected elementary Weber weight. -/

public section

open Real Set Filter
open GiantVortex.PrivateWeberModelKernel
open scoped Topology

namespace GiantVortex.PrivateWeberModelCalculus

theorem reflected_weight_eq (ν x : ℝ) :
    weight ν (-x) = x ^ ((ν - 1) / 2) * exp (-(x ^ 2) / 4) := by
  simp only [weight, neg_neg, neg_sq]

theorem reflected_weight_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < weight ν (-x) :=
  weight_pos ν (neg_neg_of_pos hx)

theorem reflected_weight_square (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    weight ν (-x) ^ 2 = x ^ (ν - 1) * exp (-(x ^ 2) / 2) := by
  simpa only [neg_neg, neg_sq] using weight_square ν (neg_neg_of_pos hx)

theorem reflected_weight_contDiffOn (ν : ℝ) :
    ContDiffOn ℝ 2 (fun x : ℝ => weight ν (-x)) (Ioi 0) := by
  have hp : ContDiffOn ℝ 2 (fun x : ℝ => x ^ ((ν - 1) / 2)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => hx.ne')
  have he : ContDiffOn ℝ 2 (fun x : ℝ => exp (-(x ^ 2) / 4)) (Ioi 0) :=
    ((contDiffOn_id.pow 2).neg.div_const 4).exp
  apply (hp.mul he).congr
  intro x hx
  exact reflected_weight_eq ν x

theorem reflected_weight_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => weight ν (-y))
      (weight ν (-x) * (((ν - 1) / 2) / x - x / 2)) x := by
  have hp : HasDerivAt (fun y : ℝ => y ^ ((ν - 1) / 2))
      (((ν - 1) / 2) * x ^ ((ν - 1) / 2 - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hi : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const 4 using 1
    norm_num
    ring
  have he := hi.exp
  have hd : HasDerivAt (fun y : ℝ => weight ν (-y))
      ((((ν - 1) / 2) * x ^ ((ν - 1) / 2 - 1)) * exp (-(x ^ 2) / 4) +
        x ^ ((ν - 1) / 2) * (exp (-(x ^ 2) / 4) * (-x / 2))) x := by
    apply (hp.mul he).congr_of_eventuallyEq
    exact Eventually.of_forall (fun y => reflected_weight_eq ν y)
  have hpow : x ^ ((ν - 1) / 2 - 1) = x ^ ((ν - 1) / 2) / x :=
    rpow_sub_one hx.ne' ((ν - 1) / 2)
  have hvalue :
      (((ν - 1) / 2) * x ^ ((ν - 1) / 2 - 1)) * exp (-(x ^ 2) / 4) +
        x ^ ((ν - 1) / 2) * (exp (-(x ^ 2) / 4) * (-x / 2)) =
      weight ν (-x) * (((ν - 1) / 2) / x - x / 2) := by
    rw [reflected_weight_eq, hpow]
    field_simp [hx.ne']
    ring
  exact hvalue ▸ hd

theorem reflected_weight_deriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => weight ν (-y)) x =
      weight ν (-x) * (((ν - 1) / 2) / x - x / 2) :=
  (reflected_weight_hasDerivAt ν hx).deriv

theorem reflected_weight_log_deriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => weight ν (-y)) x / weight ν (-x) =
      ((ν - 1) / 2) / x - x / 2 := by
  rw [reflected_weight_deriv ν hx]
  field_simp [(reflected_weight_pos ν hx).ne', hx.ne']

theorem logarithmicSlope_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((ν - 1) / 2) / y - y / 2)
      (-((ν - 1) / 2) / x ^ 2 - 1 / 2) x := by
  have hd := ((hasDerivAt_const x ((ν - 1) / 2)).fun_div
    (hasDerivAt_id x) hx.ne').sub ((hasDerivAt_id x).div_const 2)
  convert hd using 1
  <;> simp only [Pi.sub_def, id_eq, zero_mul, mul_one, zero_sub]

theorem reflected_weight_deriv_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun y : ℝ => weight ν (-y)))
      ((x ^ 2 / 4 - ν / 2 +
          (((ν - 1) / 2) * (((ν - 1) / 2) - 1)) / x ^ 2) * weight ν (-x)) x := by
  have hd := (reflected_weight_hasDerivAt ν hx).mul (logarithmicSlope_hasDerivAt ν hx)
  have hraw : HasDerivAt (deriv (fun y : ℝ => weight ν (-y)))
      ((weight ν (-x) * (((ν - 1) / 2) / x - x / 2)) *
          (((ν - 1) / 2) / x - x / 2) +
        weight ν (-x) * (-((ν - 1) / 2) / x ^ 2 - 1 / 2)) x := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact reflected_weight_deriv ν hy
  have hvalue :
      (weight ν (-x) * (((ν - 1) / 2) / x - x / 2)) *
          (((ν - 1) / 2) / x - x / 2) +
        weight ν (-x) * (-((ν - 1) / 2) / x ^ 2 - 1 / 2) =
      (x ^ 2 / 4 - ν / 2 +
        (((ν - 1) / 2) * (((ν - 1) / 2) - 1)) / x ^ 2) * weight ν (-x) := by
    field_simp [hx.ne']
    ring
  exact hvalue ▸ hraw

theorem reflected_weight_second_deriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y : ℝ => weight ν (-y))) x =
      (x ^ 2 / 4 - ν / 2 +
        (((ν - 1) / 2) * (((ν - 1) / 2) - 1)) / x ^ 2) * weight ν (-x) :=
  (reflected_weight_deriv_hasDerivAt ν hx).deriv

end GiantVortex.PrivateWeberModelCalculus

end
