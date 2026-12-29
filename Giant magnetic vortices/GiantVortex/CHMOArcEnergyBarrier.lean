module

public import GiantVortex.CHMOArcQualitative
import GiantVortex.CHMOGaugePositivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-arc tilted-energy obstruction

The energies use the supplied state velocity coordinate, including at finite
endpoints. All differentiation comes from the actual within-interval state
equation. These finite obstructions require no normal endpoint or global
classical profile extension.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOFiniteStateArc

/-- The literal scalar energy, evaluated on an actual state. -/
@[expose] noncomputable def scalarStateEnergy (κ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  z 1 ^ 2 / 2 - κ ^ 2 * (z 0 ^ 4 / 4 - z 0 ^ 2 / 2)

/-- The literal tilt used to obstruct a stationary negative minimum. -/
@[expose] noncomputable def tiltedStateEnergy (κ r : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  scalarStateEnergy κ z - κ ^ 2 / 2 * z 2 ^ 2 * (z 0 ^ 2 - r ^ 2)

theorem hasDerivWithinAt_scalarStateEnergy {κ a b t : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => scalarStateEnergy κ (Y s))
      (κ ^ 2 * Y t 2 ^ 2 * Y t 0 * Y t 1) (Icc a b) t := by
  have hψ := stateArc_coordinate_hasDerivWithinAt hY ht 0
  have hv := stateArc_coordinate_hasDerivWithinAt hY ht 1
  change HasDerivWithinAt (fun s => Y s 0) (Y t 1) (Icc a b) t at hψ
  change HasDerivWithinAt (fun s => Y s 1)
    (κ ^ 2 * Y t 0 * (Y t 0 ^ 2 - 1 + Y t 2 ^ 2)) (Icc a b) t at hv
  have hd := ((hv.fun_pow 2).div_const 2).fun_sub
    ((((hψ.fun_pow 4).div_const 4).fun_sub ((hψ.fun_pow 2).div_const 2)).const_mul (κ ^ 2))
  convert hd using 1
  · rfl
  · ring

/-- The actual within-interval derivative of the tilted energy. -/
theorem hasDerivWithinAt_tiltedStateEnergy {κ r a b t : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => tiltedStateEnergy κ r (Y s))
      (κ ^ 2 * Y t 2 * Y t 3 * (r ^ 2 - Y t 0 ^ 2)) (Icc a b) t := by
  have hψ := stateArc_coordinate_hasDerivWithinAt hY ht 0
  have hA := stateArc_coordinate_hasDerivWithinAt hY ht 2
  change HasDerivWithinAt (fun s => Y s 0) (Y t 1) (Icc a b) t at hψ
  change HasDerivWithinAt (fun s => Y s 2) (Y t 3) (Icc a b) t at hA
  have hd := (hasDerivWithinAt_scalarStateEnergy hY ht).fun_sub
    (((hA.fun_pow 2).const_mul (κ ^ 2 / 2)).fun_mul
      ((hψ.fun_pow 2).sub_const (r ^ 2)))
  convert hd using 1
  · rfl
  · ring

private theorem strict_endpoint_order_of_monotone_within_deriv_pos
    {f : ℝ → ℝ} {a b c d : ℝ} (hm : MonotoneOn f (Icc a b))
    (hc : c ∈ Ioo a b) (hd : HasDerivWithinAt f d (Icc a b) c) (hpos : 0 < d) :
    f a < f b := by
  have hab : a ≤ b := (hc.1.trans hc.2).le
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  by_contra hn
  have heq : f a = f b := le_antisymm (hm ha hb hab) (le_of_not_gt hn)
  have hfc : f c = f a := by
    have hlow := hm ha hc' hc.1.le
    have hhigh := hm hc' hb hc.2.le
    linarith only [heq, hlow, hhigh]
  have hconstant : f =ᶠ[𝓝 c] (fun _ => f c) := by
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with y hy
    have hlow := hm ha hy hy.1
    have hhigh := hm hy hb hy.2
    linarith only [heq, hfc, hlow, hhigh]
  have hzero : deriv f c = 0 := by
    simpa only [deriv_const] using hconstant.deriv_eq
  have hderiv := (hd.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv
  exact hpos.ne' (hderiv.symm.trans hzero)

/-- A scalar arc from +r to a stationary −r cannot stay inside the symmetric
strip when the initial gauge position and velocity are positive. -/
theorem no_scalar_symmetric_minimum_on_stateArc {κ r a b : ℝ}
    {Y : ℝ → (Fin 4 → ℝ)} (hab : a < b) (hκ : 0 < κ) (hr : 0 < r)
    (hY : IsStateArc κ a b Y) (hA : 0 < Y a 2) (hp : 0 < Y a 3)
    (hψa : Y a 0 = r) (hψb : Y b 0 = -r) (hvb : Y b 1 = 0)
    (hbound : ∀ t ∈ Icc a b, |Y t 0| ≤ r) : False := by
  have hgp := gauge_quadrant_of_stateArc hY hA hp
  let P : ℝ → ℝ := fun t => tiltedStateEnergy κ r (Y t)
  have hD : ∀ t ∈ Icc a b, HasDerivWithinAt P
      (κ ^ 2 * Y t 2 * Y t 3 * (r ^ 2 - Y t 0 ^ 2)) (Icc a b) t :=
    fun t ht => hasDerivWithinAt_tiltedStateEnergy hY ht
  have hgap : ∀ t ∈ Icc a b, 0 ≤ r ^ 2 - Y t 0 ^ 2 := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound t ht)
    have hm := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ r + Y t 0 by linarith only [hlo])
    nlinarith only [hm]
  have hmono : MonotoneOn P (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hD t ht).continuousWithinAt)
    · intro t ht
      exact (hD t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : t ∈ Icc a b := interior_subset ht
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg κ) (hgp t ht').1.le) (hgp t ht').2.le)
        (hgap t ht')
  have hcψ : ContinuousOn (fun t => Y t 0) (Icc a b) :=
    (continuous_apply 0).comp_continuousOn hY.1
  obtain ⟨c, hc, hczero⟩ := intermediate_value_Ioo' hab.le hcψ
    (show (0 : ℝ) ∈ Ioo (Y b 0) (Y a 0) by
      rw [hψb, hψa]
      exact ⟨by linarith only [hr], hr⟩)
  change Y c 0 = 0 at hczero
  have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hPpos : 0 < κ ^ 2 * Y c 2 * Y c 3 * (r ^ 2 - Y c 0 ^ 2) := by
    rw [hczero]
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hκ) (hgp c hc').1) (hgp c hc').2)
        (sq_pos_of_pos hr)
  have hstrict : P a < P b :=
    strict_endpoint_order_of_monotone_within_deriv_pos hmono hc (hD c hc') hPpos
  have hendpoint : P b ≤ P a := by
    dsimp only [P, tiltedStateEnergy, scalarStateEnergy]
    rw [hψb, hψa, hvb]
    nlinarith only [sq_nonneg (Y a 1)]
  exact hstrict.not_ge hendpoint

/-- The scalar second derivative is the literal CHMO acceleration at an
interior point. This is derived locally from the actual state coordinates. -/
theorem stateArc_scalar_second_deriv {κ a b c : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hc : c ∈ Ioo a b) :
    deriv (deriv (fun t => Y t 0)) c =
      κ ^ 2 * Y c 0 * (Y c 0 ^ 2 - 1 + Y c 2 ^ 2) := by
  have hfirst : deriv (fun t => Y t 0) =ᶠ[𝓝 c] (fun t => Y t 1) := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with t ht
    have hd := stateArc_coordinate_hasDerivWithinAt hY ⟨ht.1.le, ht.2.le⟩ 0
    change HasDerivWithinAt (fun s => Y s 0) (Y t 1) (Icc a b) t at hd
    exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  have hv := stateArc_coordinate_hasDerivWithinAt hY ⟨hc.1.le, hc.2.le⟩ 1
  change HasDerivWithinAt (fun t => Y t 1)
    (κ ^ 2 * Y c 0 * (Y c 0 ^ 2 - 1 + Y c 2 ^ 2)) (Icc a b) c at hv
  exact hfirst.deriv_eq.trans (hv.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).deriv

/-- An interior negative local minimum at or below −1 is incompatible with
the scalar equation and a positive gauge value. -/
theorem scalar_no_localMin_below_neg_one_on_stateArc {κ a b c : ℝ}
    {Y : ℝ → (Fin 4 → ℝ)} (hY : IsStateArc κ a b Y) (hc : c ∈ Ioo a b)
    (hκ : 0 < κ) (hA : 0 < Y c 2) (hψ : Y c 0 ≤ -1) :
    ¬ IsLocalMinOn (fun t => Y t 0) (Icc a b) c := by
  intro hmin
  have hcont : ContinuousAt (fun t => Y t 0) c :=
    (((continuous_apply 0).comp_continuousOn hY.1) c ⟨hc.1.le, hc.2.le⟩).continuousAt
      (Icc_mem_nhds hc.1 hc.2)
  have hsecond := CHMOGauge.second_deriv_nonneg_of_localMin
    (hmin.isLocalMin (Icc_mem_nhds hc.1 hc.2)) hcont
  rw [stateArc_scalar_second_deriv hY hc] at hsecond
  have hsq : 1 ≤ Y c 0 ^ 2 := by nlinarith only [hψ, sq_nonneg (Y c 0 + 1)]
  have hW : 0 < Y c 0 ^ 2 - 1 + Y c 2 ^ 2 := by nlinarith only [hsq, sq_pos_of_pos hA]
  have hneg : κ ^ 2 * Y c 0 * (Y c 0 ^ 2 - 1 + Y c 2 ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hκ) (by linarith only [hψ])) hW
  exact hneg.not_ge hsecond

end GiantVortex.CHMOFiniteStateArc

end
