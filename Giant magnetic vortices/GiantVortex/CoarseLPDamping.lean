module

public import GiantVortex.CoarseLPFixedPointState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact transport of actual coarse affine points to zero normalization.
Both operators act on the same BCF carrier. Scalar smallness, rather than
the weighted operator norm alone, supplies the unweighted uniqueness bound. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLP

local notation "E" => (Fin 4 → ℝ)
local notation "S" => (Fin 2 → ℝ)

/-- The identical masses, original R and envelope with normalization zero.
Its positive masses are derived from the supplied valid data. -/
@[expose] noncomputable def zeroWeight {Y : ℝ} (d : Data Y) : Data Y where
  m := d.m
  μ := 0
  γ := d.γ
  C := d.C
  R := d.R
  mu_nonneg := le_rfl
  mu_lt := rate_pos d
  gamma_pos := d.gamma_pos
  C_nonneg := d.C_nonneg
  continuousOn_R := d.continuousOn_R
  norm_R_le := d.norm_R_le

theorem zeroWeight_fields {Y : ℝ} (d : Data Y) :
    (zeroWeight d).m = d.m ∧ (zeroWeight d).μ = 0 ∧
    (zeroWeight d).γ = d.γ ∧ (zeroWeight d).C = d.C ∧ (zeroWeight d).R = d.R :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The actual unweighted scalar bound is no larger. No conclusion about
it is inferred merely from a weighted operator-norm estimate. -/
theorem bound_zeroWeight_le {Y : ℝ} (d : Data Y) : bound (zeroWeight d) ≤ bound d := by
  let a : ℝ := min (d.m 0) (d.m 1)
  have haμ : d.μ < a := lt_min (d.mu_lt 0) (d.mu_lt 1)
  have ha : 0 < a := lt_of_le_of_lt d.mu_nonneg haμ
  have ham : 0 < a - d.μ := sub_pos.mpr haμ
  have hap : 0 < a + d.μ := add_pos_of_pos_of_nonneg ha d.mu_nonneg
  have hid : 1 / (a - d.μ) + 1 / (a + d.μ) - 2 / a =
      (2 * d.μ ^ 2) / (a * (a - d.μ) * (a + d.μ)) := by
    field_simp [ne_of_gt ha, ne_of_gt ham, ne_of_gt hap]
    ring
  have hnonneg : 0 ≤ (2 * d.μ ^ 2) / (a * (a - d.μ) * (a + d.μ)) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (mul_nonneg ha.le ham.le) hap.le)
  have hsum : 2 / a ≤ 1 / (a - d.μ) + 1 / (a + d.μ) := by
    linarith only [hid, hnonneg]
  have hA : 0 ≤ d.C * Real.exp (-d.γ * Y) := mul_nonneg d.C_nonneg (Real.exp_pos _).le
  change d.C * Real.exp (-d.γ * Y) * (1 / (a - 0) + 1 / (a + 0)) ≤
    d.C * Real.exp (-d.γ * Y) * (1 / (a - d.μ) + 1 / (a + d.μ))
  simp only [sub_zero, add_zero]
  calc
    _ = d.C * Real.exp (-d.γ * Y) * (2 / a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hA

private theorem damping_value_bound {Y : ℝ} (d : Data Y)
    (w : Ici Y →ᵇ E) (y : Ici Y) :
    ‖Real.exp (-d.μ * ((y : ℝ) - Y)) • w y‖ ≤ ‖w‖ := by
  have he : Real.exp (-d.μ * ((y : ℝ) - Y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr d.mu_nonneg) (sub_nonneg.mpr y.property))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * ‖w y‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ‖w‖ := by simpa only [one_mul] using w.norm_coe_le_norm y

/-- The actual bounded damping operator. No growing-weight operator on
arbitrary unweighted BCF functions is asserted. -/
@[expose] noncomputable def damping {Y : ℝ} (d : Data Y) :
    (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun w => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => Real.exp (-d.μ * ((y : ℝ) - Y)) • w y)
        (by fun_prop) ‖w‖ (by exact damping_value_bound d w)
      map_add' := fun w z => by
        ext y i
        change Real.exp (-d.μ * ((y : ℝ) - Y)) * (w y i + z y i) =
          Real.exp (-d.μ * ((y : ℝ) - Y)) * w y i +
          Real.exp (-d.μ * ((y : ℝ) - Y)) * z y i
        ring
      map_smul' := fun c w => by
        ext y i
        change Real.exp (-d.μ * ((y : ℝ) - Y)) * (c * w y i) =
          c * (Real.exp (-d.μ * ((y : ℝ) - Y)) * w y i)
        ring }
    1 (by
      intro w
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg w)).mpr
      exact damping_value_bound d w)

theorem damping_apply {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) (y : Ici Y) :
    damping d w y = Real.exp (-d.μ * ((y : ℝ) - Y)) • w y := rfl

theorem norm_damping_le {Y : ℝ} (d : Data Y) : ‖damping d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg w)).mpr
  exact damping_value_bound d w

theorem damping_at_cutoff {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) :
    damping d w ⟨Y, le_rfl⟩ = w ⟨Y, le_rfl⟩ := by
  rw [damping_apply]
  simp only [sub_self, mul_zero, Real.exp_zero, one_smul]

theorem damping_zeroWeight {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) :
    damping (zeroWeight d) w = w := by
  ext y i
  rw [damping_apply]
  simp only [zeroWeight, neg_zero, zero_mul, Real.exp_zero, one_smul]

/-- The same original R intertwines with scalar damping at every ray time. -/
theorem forcing_damping_eq {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (s : ℝ) (hs : Y ≤ s) :
    forcing (zeroWeight d) (damping d w) s =
      Real.exp (-d.μ * (s - Y)) • forcing d w s := by
  rw [forcing_eq_on_ray (zeroWeight d) (damping d w) s hs,
    forcing_eq_on_ray d w s hs, damping_apply]
  exact (d.R s).map_smul _ _

private theorem stable_exp_transport (Y m μ y s : ℝ) :
    Real.exp (-μ * (y - Y)) * Real.exp (-(m - μ) * (y - s)) =
      Real.exp (-m * (y - s)) * Real.exp (-μ * (s - Y)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem unstable_exp_transport (Y m μ y s : ℝ) :
    Real.exp (-μ * (y - Y)) * Real.exp (-(m + μ) * (s - y)) =
      Real.exp (-m * (s - y)) * Real.exp (-μ * (s - Y)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem stable_integral_transport {Y : ℝ} (d : Data Y)
    (w : Ici Y →ᵇ E) (j : Fin 2) (i : Fin 4) (y : Ici Y) :
    Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (∫ s in Y..(y : ℝ), Real.exp (-(d.m j - d.μ) * ((y : ℝ) - s)) * forcing d w s i) =
      ∫ s in Y..(y : ℝ), Real.exp (-d.m j * ((y : ℝ) - s)) *
        forcing (zeroWeight d) (damping d w) s i := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc Y (y : ℝ) := by simpa only [uIcc_of_le y.property] using hs
  have hf := congrArg (fun v : E => v i) (forcing_damping_eq d w s hs'.1)
  change forcing (zeroWeight d) (damping d w) s i =
    Real.exp (-d.μ * (s - Y)) * forcing d w s i at hf
  dsimp only
  rw [hf]
  calc
    _ = (Real.exp (-d.μ * ((y : ℝ) - Y)) *
        Real.exp (-(d.m j - d.μ) * ((y : ℝ) - s))) * forcing d w s i := by ring
    _ = _ := by rw [stable_exp_transport]; ring

private theorem unstable_integral_transport {Y : ℝ} (d : Data Y)
    (w : Ici Y →ᵇ E) (j : Fin 2) (i : Fin 4) (y : Ici Y) :
    Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (-(∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m j + d.μ) * (s - (y : ℝ))) * forcing d w s i)) =
      -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.m j * (s - (y : ℝ))) *
        forcing (zeroWeight d) (damping d w) s i) := by
  calc
    _ = -(Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m j + d.μ) * (s - (y : ℝ))) * forcing d w s i)) := by ring
    _ = -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (Real.exp (-(d.m j + d.μ) * (s - (y : ℝ))) * forcing d w s i)) := by
      rw [integral_const_mul]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ici
      intro s hs
      have hf := congrArg (fun v : E => v i)
        (forcing_damping_eq d w s (y.property.trans hs))
      change forcing (zeroWeight d) (damping d w) s i =
        Real.exp (-d.μ * (s - Y)) * forcing d w s i at hf
      dsimp only
      rw [hf]
      calc
        _ = (Real.exp (-d.μ * ((y : ℝ) - Y)) *
            Real.exp (-(d.m j + d.μ) * (s - (y : ℝ)))) * forcing d w s i := by ring
        _ = _ := by rw [unstable_exp_transport]; ring

theorem damping_homogeneous {Y : ℝ} (d : Data Y) (u : S) :
    damping d (homogeneous d u) = homogeneous (zeroWeight d) u := by
  ext y i
  rw [damping_apply, homogeneous_apply, homogeneous_apply]
  dsimp only [zeroWeight]
  simp only [sub_zero]
  fin_cases i
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - Y)) * u 0) =
      Real.exp (-d.m 0 * ((y : ℝ) - Y)) * u 0
    rw [← mul_assoc, stable_exp_transport]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - Y)) * u 1) =
      Real.exp (-d.m 1 * ((y : ℝ) - Y)) * u 1
    rw [← mul_assoc, stable_exp_transport]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) * 0 = 0
    ring
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) * 0 = 0
    ring

/-- Literal finite/tail integral intertwining, on exactly the same BCF space. -/
theorem damping_linearPart {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) :
    damping d (linearPart d w) = linearPart (zeroWeight d) (damping d w) := by
  ext y i
  rw [damping_apply, linearPart_apply, linearPart_apply]
  dsimp only [zeroWeight]
  simp only [sub_zero, add_zero]
  fin_cases i
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (∫ s in Y..(y : ℝ), Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - s)) * forcing d w s 0) =
      ∫ s in Y..(y : ℝ), Real.exp (-d.m 0 * ((y : ℝ) - s)) *
        forcing (zeroWeight d) (damping d w) s 0
    exact stable_integral_transport d w 0 0 y
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (∫ s in Y..(y : ℝ), Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - s)) * forcing d w s 1) =
      ∫ s in Y..(y : ℝ), Real.exp (-d.m 1 * ((y : ℝ) - s)) *
        forcing (zeroWeight d) (damping d w) s 1
    exact stable_integral_transport d w 1 1 y
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (-(∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m 0 + d.μ) * (s - (y : ℝ))) * forcing d w s 2)) =
      -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.m 0 * (s - (y : ℝ))) *
        forcing (zeroWeight d) (damping d w) s 2)
    exact unstable_integral_transport d w 0 2 y
  · change Real.exp (-d.μ * ((y : ℝ) - Y)) *
        (-(∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m 1 + d.μ) * (s - (y : ℝ))) * forcing d w s 3)) =
      -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.m 1 * (s - (y : ℝ))) *
        forcing (zeroWeight d) (damping d w) s 3)
    exact unstable_integral_transport d w 1 3 y

/-- This is transport of the same actual point, not a new existence premise. -/
theorem damping_fixedPoint {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) :
    damping d w = homogeneous (zeroWeight d) u +
      linearPart (zeroWeight d) (damping d w) := by
  calc
    damping d w = damping d (homogeneous d u + linearPart d w) := congrArg (damping d) hw
    _ = damping d (homogeneous d u) + damping d (linearPart d w) := map_add _ _ _
    _ = _ := by rw [damping_homogeneous, damping_linearPart]

/-- Unweighted uniqueness uses derived scalar smallness. The competitor
ranges over the entire unweighted BCF carrier. -/
theorem eq_damped_fixedPoint {Y : ℝ} (d : Data Y)
    (hB : bound d ≤ (1 / 2 : ℝ)) (u : S)
    (w v : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w)
    (hv : v = homogeneous (zeroWeight d) u + linearPart (zeroWeight d) v) :
    v = damping d w := by
  obtain ⟨z, _, hz⟩ := existsUnique_fixedPoint (zeroWeight d)
    ((bound_zeroWeight_le d).trans hB) u
  exact (hz v hv).trans (hz (damping d w) (damping_fixedPoint d u w hw)).symm

/-- The unnormalized actual state equation follows from exact integral
transport. There is no total derivative assertion at the cutoff. -/
theorem damped_fixedPoint_hasDerivAt_on_Ioi {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w)
    (y : ℝ) (hy : Y < y) :
    HasDerivAt (fun t : ℝ => damping d w (projIci Y t))
      (![ -d.m 0 * damping d w ⟨y, hy.le⟩ 0,
          -d.m 1 * damping d w ⟨y, hy.le⟩ 1,
           d.m 0 * damping d w ⟨y, hy.le⟩ 2,
           d.m 1 * damping d w ⟨y, hy.le⟩ 3] + d.R y (damping d w ⟨y, hy.le⟩)) y := by
  simpa only [zeroWeight, sub_zero, add_zero] using
    fixedPoint_hasDerivAt_on_Ioi (zeroWeight d) u (damping d w)
      (damping_fixedPoint d u w hw) y hy

theorem damped_fixedPoint_contDiffOn_one {Y : ℝ} (d : Data Y) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) :
    ContDiffOn ℝ 1 (fun t : ℝ => damping d w (projIci Y t)) (Ioi Y) :=
  fixedPoint_contDiffOn_one (zeroWeight d) u (damping d w) (damping_fixedPoint d u w hw)

/-- The quantitative damped bound is valid also at mu zero; decay is a
separate conclusion requiring a strictly positive actual weight. -/
theorem norm_damped_fixedPoint_apply_le {Y : ℝ} (d : Data Y)
    (hB : bound d ≤ (1 / 2 : ℝ)) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) (y : Ici Y) :
    ‖damping d w y‖ ≤ (2 * ‖u‖) * Real.exp (-d.μ * ((y : ℝ) - Y)) := by
  rw [damping_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-d.μ * ((y : ℝ) - Y)) * ‖w‖ :=
      mul_le_mul_of_nonneg_left (w.norm_coe_le_norm y) (Real.exp_pos _).le
    _ ≤ Real.exp (-d.μ * ((y : ℝ) - Y)) * (2 * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_fixedPoint_le d hB u w hw) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- Positive normalization produces actual full-state decay. No decay
claim is made by this theorem when the normalization is zero. -/
theorem damped_fixedPoint_tendsto_zero {Y : ℝ} (d : Data Y) (hμ : 0 < d.μ)
    (hB : bound d ≤ (1 / 2 : ℝ)) (u : S)
    (w : Ici Y →ᵇ E) (hw : w = homogeneous d u + linearPart d w) :
    Tendsto (fun t : ℝ => damping d w (projIci Y t)) atTop (𝓝 (0 : E)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-d.μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ))
  have hbound : Tendsto (fun t : ℝ => (2 * ‖u‖) * Real.exp (-d.μ * (t - Y)))
      atTop (𝓝 0) := by
    have h := he.const_mul ((2 * ‖u‖) * Real.exp (d.μ * Y))
    convert h using 1
    · ext t
      rw [show -d.μ * (t - Y) = d.μ * Y + -d.μ * t by ring, Real.exp_add]
      ring
    · simp only [mul_zero]
  apply squeeze_zero_norm' (a := fun t : ℝ => (2 * ‖u‖) * Real.exp (-d.μ * (t - Y)))
  · filter_upwards [eventually_ge_atTop Y] with t ht
    rw [projIci_of_mem (a := Y) (x := t) ht]
    exact norm_damped_fixedPoint_apply_le d hB u w hw ⟨t, ht⟩
  · exact hbound

end GiantVortex.CoarseLP

end
