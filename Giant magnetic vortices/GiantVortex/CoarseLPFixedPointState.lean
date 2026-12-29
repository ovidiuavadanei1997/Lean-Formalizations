module

public import GiantVortex.CoarseLPOperator
public import GiantVortex.LinearAffineFixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual coarse fixed points and their interior normalized equation.
The scalar smallness condition is explicit ordinary input. No physical mode,
raw completeness, parameter continuity or cutoff derivative is assumed. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace GiantVortex.CoarseLP

local notation "E" => (Fin 4 → ℝ)
local notation "S" => (Fin 2 → ℝ)

/-- The actual scalar bound produces a unique point in the whole BCF space. -/
theorem existsUnique_fixedPoint {Y : ℝ} (d : Data Y)
    (hB : bound d ≤ (1 / 2 : ℝ)) (u : S) :
    ∃! w : Ici Y →ᵇ E, w = homogeneous d u + linearPart d w :=
  LinearAffineFixedPoint.existsUnique_affine_fixedPoint
    (linearPart d) (homogeneous d u) ((norm_linearPart_le d).trans hB)

/-- The factor-two bound is derived for every actual affine point. -/
theorem norm_fixedPoint_le {Y : ℝ} (d : Data Y)
    (hB : bound d ≤ (1 / 2 : ℝ)) (u : S) (w : Ici Y →ᵇ E)
    (hw : w = homogeneous d u + linearPart d w) : ‖w‖ ≤ 2 * ‖u‖ := by
  have hH : ‖homogeneous d u‖ ≤ ‖u‖ := by
    calc
      ‖homogeneous d u‖ ≤ ‖homogeneous d‖ * ‖u‖ := (homogeneous d).le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_homogeneous_le d) (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  exact (LinearAffineFixedPoint.norm_affine_fixedPoint_le
    (linearPart d) (homogeneous d u) w ((norm_linearPart_le d).trans hB) hw).trans
      (mul_le_mul_of_nonneg_left hH (by norm_num))

/-- Evaluation gives the original stable data at the actual cutoff. -/
theorem stable_trace_of_fixedPoint {Y : ℝ} (d : Data Y)
    (u : S) (w : Ici Y →ᵇ E)
    (hw : w = homogeneous d u + linearPart d w) :
    w ⟨Y, le_rfl⟩ 0 = u 0 ∧ w ⟨Y, le_rfl⟩ 1 = u 1 := by
  have h0 := congrArg (fun V : Ici Y →ᵇ E => V ⟨Y, le_rfl⟩ 0) hw
  have h1 := congrArg (fun V : Ici Y →ᵇ E => V ⟨Y, le_rfl⟩ 1) hw
  have hH := homogeneous_at_cutoff d u
  have hK := linearPart_stable_at_cutoff d w
  constructor
  · simpa [BoundedContinuousFunction.add_apply, hH, hK.1] using h0
  · simpa [BoundedContinuousFunction.add_apply, hH, hK.2] using h1

/-- Linearity of the actual fixed-point relation requires no extra output
property or chosen solution function. -/
theorem add_fixedPoints {Y : ℝ} (d : Data Y) (u v : S)
    (w z : Ici Y →ᵇ E)
    (hw : w = homogeneous d u + linearPart d w)
    (hz : z = homogeneous d v + linearPart d z) :
    w + z = homogeneous d (u + v) + linearPart d (w + z) := by
  calc
    w + z = (homogeneous d u + linearPart d w) +
        (homogeneous d v + linearPart d z) := congrArg₂ (· + ·) hw hz
    _ = _ := by rw [map_add, map_add]; abel

theorem smul_fixedPoint {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) (c : ℝ) :
    c • w = homogeneous d (c • u) + linearPart d (c • w) := by
  calc
    c • w = c • (homogeneous d u + linearPart d w) := congrArg (c • ·) hw
    _ = _ := by
      rw [(homogeneous d).map_smul c u, (linearPart d).map_smul c w]
      ext y i
      change c * (homogeneous d u y i + linearPart d w y i) =
        c * homogeneous d u y i + c * linearPart d w y i
      ring

private theorem stableOperator_hasDerivAt {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) (w : Ici Y →ᵇ E)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => stableOperator d r hr i w (projIci Y t))
      (-r * stableOperator d r hr i w ⟨y, hy.le⟩ + forcing d w y i) y := by
  have hd := (CoarseLPScalar.responses_hasDerivAt (a := r) (b := 1)
    (γ := d.γ) (M := d.C * ‖w‖) (by norm_num) d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) y hy).1
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hy] with t ht
  rw [projIci_of_mem (a := Y) (x := t) ht]
  rfl

private theorem unstableOperator_hasDerivAt {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) (w : Ici Y →ᵇ E)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => unstableOperator d r hr i w (projIci Y t))
      (r * unstableOperator d r hr i w ⟨y, hy.le⟩ + forcing d w y i) y := by
  have hd := (CoarseLPScalar.responses_hasDerivAt (a := 0) (b := r)
    (γ := d.γ) (M := d.C * ‖w‖) hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) y hy).2
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hy] with t ht
  rw [projIci_of_mem (a := Y) (x := t) ht]
  rfl

/-- The actual coarse integrals have their true first-order derivatives
strictly inside the ray, without a derivative of their BCF input. -/
theorem linearPart_hasDerivAt_on_Ioi {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => linearPart d w (projIci Y t))
      (![ -(d.m 0 - d.μ) * linearPart d w ⟨y, hy.le⟩ 0,
          -(d.m 1 - d.μ) * linearPart d w ⟨y, hy.le⟩ 1,
           (d.m 0 + d.μ) * linearPart d w ⟨y, hy.le⟩ 2,
           (d.m 1 + d.μ) * linearPart d w ⟨y, hy.le⟩ 3] + forcing d w y) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt
      (fun t : ℝ => stableOperator d (d.m 0 - d.μ) (stable_rate_pos d 0) 0 w (projIci Y t))
      (-(d.m 0 - d.μ) * stableOperator d (d.m 0 - d.μ) (stable_rate_pos d 0) 0 w
        ⟨y, hy.le⟩ + forcing d w y 0) y
    exact stableOperator_hasDerivAt d _ _ 0 w y hy
  · change HasDerivAt
      (fun t : ℝ => stableOperator d (d.m 1 - d.μ) (stable_rate_pos d 1) 1 w (projIci Y t))
      (-(d.m 1 - d.μ) * stableOperator d (d.m 1 - d.μ) (stable_rate_pos d 1) 1 w
        ⟨y, hy.le⟩ + forcing d w y 1) y
    exact stableOperator_hasDerivAt d _ _ 1 w y hy
  · change HasDerivAt
      (fun t : ℝ => unstableOperator d (d.m 0 + d.μ) (unstable_rate_pos d 0) 2 w (projIci Y t))
      ((d.m 0 + d.μ) * unstableOperator d (d.m 0 + d.μ) (unstable_rate_pos d 0) 2 w
        ⟨y, hy.le⟩ + forcing d w y 2) y
    exact unstableOperator_hasDerivAt d _ _ 2 w y hy
  · change HasDerivAt
      (fun t : ℝ => unstableOperator d (d.m 1 + d.μ) (unstable_rate_pos d 1) 3 w (projIci Y t))
      ((d.m 1 + d.μ) * unstableOperator d (d.m 1 + d.μ) (unstable_rate_pos d 1) 3 w
        ⟨y, hy.le⟩ + forcing d w y 3) y
    exact unstableOperator_hasDerivAt d _ _ 3 w y hy

private theorem exp_hasDerivAt (Y r u y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-r * (t - Y)) * u)
      (-r * (Real.exp (-r * (y - Y)) * u)) y := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-r * (t - Y)))
      (Real.exp (-r * (y - Y)) * (-r)) y := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id y).sub_const Y).const_mul (-r)).exp
  exact (he.mul_const u).congr_deriv (by ring)

theorem homogeneous_hasDerivAt_on_Ioi {Y : ℝ} (d : Data Y) (u : S)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => homogeneous d u (projIci Y t))
      (![ -(d.m 0 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 0,
          -(d.m 1 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 1, 0, 0] : E) y := by
  have hd : HasDerivAt
      (fun t : ℝ => (![Real.exp (-(d.m 0 - d.μ) * (t - Y)) * u 0,
        Real.exp (-(d.m 1 - d.μ) * (t - Y)) * u 1, 0, 0] : E))
      (![ -(d.m 0 - d.μ) * (Real.exp (-(d.m 0 - d.μ) * (y - Y)) * u 0),
          -(d.m 1 - d.μ) * (Real.exp (-(d.m 1 - d.μ) * (y - Y)) * u 1), 0, 0] : E) y := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact exp_hasDerivAt Y _ _ y
    · exact exp_hasDerivAt Y _ _ y
    · exact hasDerivAt_const y (0 : ℝ)
    · exact hasDerivAt_const y (0 : ℝ)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hy] with t ht
  rw [projIci_of_mem (a := Y) (x := t) ht, homogeneous_apply]

/-- Every actual coarse affine point is a genuine normalized spectral state
on the interior. The coefficient is the original R at the actual real time. -/
theorem fixedPoint_hasDerivAt_on_Ioi {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => w (projIci Y t))
      (![ -(d.m 0 - d.μ) * w ⟨y, hy.le⟩ 0,
          -(d.m 1 - d.μ) * w ⟨y, hy.le⟩ 1,
           (d.m 0 + d.μ) * w ⟨y, hy.le⟩ 2,
           (d.m 1 + d.μ) * w ⟨y, hy.le⟩ 3] + d.R y (w ⟨y, hy.le⟩)) y := by
  have hsum := (homogeneous_hasDerivAt_on_Ioi d u y hy).add
    (linearPart_hasDerivAt_on_Ioi d w y hy)
  have hpoint : w ⟨y, hy.le⟩ =
      homogeneous d u ⟨y, hy.le⟩ + linearPart d w ⟨y, hy.le⟩ :=
    congrArg (fun V : Ici Y →ᵇ E => V ⟨y, hy.le⟩) hw
  have hzero := homogeneous_apply d u ⟨y, hy.le⟩
  have hvel0 : homogeneous d u ⟨y, hy.le⟩ 2 = 0 := by rw [hzero]; rfl
  have hvel1 : homogeneous d u ⟨y, hy.le⟩ 3 = 0 := by rw [hzero]; rfl
  rw [← forcing_eq_on_ray d w y hy.le]
  have hderiv :
      (![ -(d.m 0 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 0,
          -(d.m 1 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 1, 0, 0] : E) +
        (![ -(d.m 0 - d.μ) * linearPart d w ⟨y, hy.le⟩ 0,
            -(d.m 1 - d.μ) * linearPart d w ⟨y, hy.le⟩ 1,
             (d.m 0 + d.μ) * linearPart d w ⟨y, hy.le⟩ 2,
             (d.m 1 + d.μ) * linearPart d w ⟨y, hy.le⟩ 3] + forcing d w y) =
      ![ -(d.m 0 - d.μ) * w ⟨y, hy.le⟩ 0,
          -(d.m 1 - d.μ) * w ⟨y, hy.le⟩ 1,
           (d.m 0 + d.μ) * w ⟨y, hy.le⟩ 2,
           (d.m 1 + d.μ) * w ⟨y, hy.le⟩ 3] + forcing d w y := by
    ext i
    have hp := congrArg (fun z : E => z i) hpoint
    fin_cases i
    · change -(d.m 0 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 0 +
          (-(d.m 0 - d.μ) * linearPart d w ⟨y, hy.le⟩ 0 + forcing d w y 0) =
        -(d.m 0 - d.μ) * w ⟨y, hy.le⟩ 0 + forcing d w y 0
      change w ⟨y, hy.le⟩ 0 = homogeneous d u ⟨y, hy.le⟩ 0 +
        linearPart d w ⟨y, hy.le⟩ 0 at hp
      rw [hp]
      ring
    · change -(d.m 1 - d.μ) * homogeneous d u ⟨y, hy.le⟩ 1 +
          (-(d.m 1 - d.μ) * linearPart d w ⟨y, hy.le⟩ 1 + forcing d w y 1) =
        -(d.m 1 - d.μ) * w ⟨y, hy.le⟩ 1 + forcing d w y 1
      change w ⟨y, hy.le⟩ 1 = homogeneous d u ⟨y, hy.le⟩ 1 +
        linearPart d w ⟨y, hy.le⟩ 1 at hp
      rw [hp]
      ring
    · change 0 + ((d.m 0 + d.μ) * linearPart d w ⟨y, hy.le⟩ 2 + forcing d w y 2) =
        (d.m 0 + d.μ) * w ⟨y, hy.le⟩ 2 + forcing d w y 2
      change w ⟨y, hy.le⟩ 2 = homogeneous d u ⟨y, hy.le⟩ 2 +
        linearPart d w ⟨y, hy.le⟩ 2 at hp
      rw [hvel0, zero_add] at hp
      rw [hp]
      ring
    · change 0 + ((d.m 1 + d.μ) * linearPart d w ⟨y, hy.le⟩ 3 + forcing d w y 3) =
        (d.m 1 + d.μ) * w ⟨y, hy.le⟩ 3 + forcing d w y 3
      change w ⟨y, hy.le⟩ 3 = homogeneous d u ⟨y, hy.le⟩ 3 +
        linearPart d w ⟨y, hy.le⟩ 3 at hp
      rw [hvel1, zero_add] at hp
      rw [hp]
      ring
  rw [hderiv] at hsum
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t =>
    congrArg (fun V : Ici Y →ᵇ E => V (projIci Y t)) hw)

/-- C1 is derived only on the actual open ray. The actual BCF state remains
continuous through its cutoff, without an ordinary cutoff derivative claim. -/
theorem fixedPoint_contDiffOn_one {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) :
    ContDiffOn ℝ 1 (fun t : ℝ => w (projIci Y t)) (Ioi Y) := by
  let W : ℝ → E := fun t => w (projIci Y t)
  let V : ℝ → E := fun t =>
    ![ -(d.m 0 - d.μ) * W t 0, -(d.m 1 - d.μ) * W t 1,
        (d.m 0 + d.μ) * W t 2, (d.m 1 + d.μ) * W t 3] + d.R t (W t)
  have hW : Continuous W := w.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk (fun t => le_max_left Y t))
  have hD : ∀ t ∈ Ioi Y, HasDerivAt W (V t) t := by
    intro t ht
    simpa only [W, V, projIci_of_mem (a := Y) (x := t) ht.le] using
      fixedPoint_hasDerivAt_on_Ioi d u w hw t ht
  have hdiag : Continuous (fun t : ℝ =>
      (![ -(d.m 0 - d.μ) * W t 0, -(d.m 1 - d.μ) * W t 1,
           (d.m 0 + d.μ) * W t 2, (d.m 1 + d.μ) * W t 3] : E)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  have hV : ContinuousOn V (Ioi Y) :=
    (hdiag.continuousOn.add (d.continuousOn_R.clm_apply hW.continuousOn)).mono
      Ioi_subset_Ici_self
  change ContDiffOn ℝ 1 W (Ioi Y)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt, by norm_num, ?_⟩
  exact contDiffOn_zero.mpr (hV.congr (fun t ht => (hD t ht).deriv))

end GiantVortex.CoarseLP

end
