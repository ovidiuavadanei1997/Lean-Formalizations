module

public import GiantVortex.CoarseLPForcing
public import GiantVortex.CoarseLPScalar
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.CoarseLP

local notation "E" => (Fin 4 → ℝ)
local notation "S" => (Fin 2 → ℝ)

private theorem stable_floor_pos {Y : ℝ} (d : Data Y) :
    0 < min (d.m 0) (d.m 1) - d.μ :=
  sub_pos.mpr (lt_min (d.mu_lt 0) (d.mu_lt 1))

private theorem unstable_floor_pos {Y : ℝ} (d : Data Y) :
    0 < min (d.m 0) (d.m 1) + d.μ :=
  add_pos_of_pos_of_nonneg (lt_min (rate_pos d 0) (rate_pos d 1)) d.mu_nonneg

/-- The published coarse LP constant, with its positive denominators derived
from the actual allowed normalization weight. -/
@[expose] noncomputable def bound {Y : ℝ} (d : Data Y) : ℝ :=
  d.C * Real.exp (-d.γ * Y) *
    (1 / (min (d.m 0) (d.m 1) - d.μ) + 1 / (min (d.m 0) (d.m 1) + d.μ))

theorem bound_nonneg {Y : ℝ} (d : Data Y) : 0 ≤ bound d :=
  mul_nonneg (mul_nonneg d.C_nonneg (Real.exp_pos _).le)
    (add_nonneg (one_div_nonneg.mpr (stable_floor_pos d).le)
      (one_div_nonneg.mpr (unstable_floor_pos d).le))

private theorem scalar_cont_stable {Y : ℝ} (d : Data Y) (r : ℝ)
    (i : Fin 4) (w : Ici Y →ᵇ E) :
    ContinuousOn (fun y : ℝ =>
      ∫ s in Y..y, Real.exp (-r * (y - s)) * forcing d w s i) (Ici Y) := by
  exact (CoarseLPScalar.responses_continuousOn (a := r) (b := 1) (γ := d.γ)
    (M := d.C * ‖w‖) (by norm_num) d.gamma_pos (mul_nonneg d.C_nonneg (norm_nonneg w))
    (continuousOn_forcing_coord d w i) (fun s hs => abs_forcing_coord_le d w i s hs)).1

private theorem scalar_cont_unstable {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) :
    ContinuousOn (fun y : ℝ =>
      -(∫ s : ℝ in Ici y, Real.exp (-r * (s - y)) * forcing d w s i)) (Ici Y) := by
  exact (CoarseLPScalar.responses_continuousOn (a := 0) (b := r) (γ := d.γ)
    (M := d.C * ‖w‖) hr d.gamma_pos (mul_nonneg d.C_nonneg (norm_nonneg w))
    (continuousOn_forcing_coord d w i) (fun s hs => abs_forcing_coord_le d w i s hs)).2.1

private theorem scalar_int_stable {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) (y : Ici Y) :
    IntervalIntegrable (fun s => Real.exp (-r * ((y : ℝ) - s)) * forcing d w s i)
      volume Y (y : ℝ) :=
  (CoarseLPScalar.stable_response_bounds hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) (y : ℝ) y.property).1

private theorem scalar_int_unstable {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) (y : Ici Y) :
    IntegrableOn (fun s : ℝ => Real.exp (-r * (s - (y : ℝ))) * forcing d w s i)
      (Ici (y : ℝ)) :=
  (CoarseLPScalar.unstable_response_bounds hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) (y : ℝ) y.property).1

private theorem scalar_bound_stable {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) (y : Ici Y) :
    ‖∫ s in Y..(y : ℝ), Real.exp (-r * ((y : ℝ) - s)) * forcing d w s i‖ ≤
      (d.C * Real.exp (-d.γ * Y) / r) * ‖w‖ := by
  have h := (CoarseLPScalar.stable_response_bounds hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) (y : ℝ) y.property).2
  rw [Real.norm_eq_abs]
  exact h.trans_eq (by ring)

private theorem scalar_bound_unstable {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) (y : Ici Y) :
    ‖-(∫ s : ℝ in Ici (y : ℝ), Real.exp (-r * (s - (y : ℝ))) * forcing d w s i)‖ ≤
      (d.C * Real.exp (-d.γ * Y) / r) * ‖w‖ := by
  have h := (CoarseLPScalar.unstable_response_bounds hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (continuousOn_forcing_coord d w i)
    (fun s hs => abs_forcing_coord_le d w i s hs) (y : ℝ) y.property).2
  have he : Real.exp (-d.γ * (y : ℝ)) ≤ Real.exp (-d.γ * Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left y.property (neg_nonpos.mpr d.gamma_pos.le))
  rw [Real.norm_eq_abs]
  calc
    _ ≤ d.C * ‖w‖ * Real.exp (-d.γ * (y : ℝ)) / (r + d.γ) := h
    _ ≤ d.C * ‖w‖ * Real.exp (-d.γ * Y) / (r + d.γ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (mul_nonneg d.C_nonneg (norm_nonneg w)))
        (add_pos hr d.gamma_pos).le
    _ ≤ d.C * ‖w‖ * Real.exp (-d.γ * Y) / r :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg d.C_nonneg (norm_nonneg w)) (Real.exp_pos _).le)
        hr (le_add_of_nonneg_right d.gamma_pos.le)
    _ = _ := by ring

@[expose] noncomputable def stableBCF {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) (w : Ici Y →ᵇ E) : Ici Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ s in Y..(y : ℝ), Real.exp (-r * ((y : ℝ) - s)) * forcing d w s i)
    (by exact (scalar_cont_stable d r i w).domRestrict)
    ((d.C * Real.exp (-d.γ * Y) / r) * ‖w‖) (by exact scalar_bound_stable d r hr i w)

@[expose] noncomputable def unstableBCF {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) (w : Ici Y →ᵇ E) : Ici Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-r * (s - (y : ℝ))) * forcing d w s i))
    (by exact (scalar_cont_unstable d r hr i w).domRestrict)
    ((d.C * Real.exp (-d.γ * Y) / r) * ‖w‖) (by exact scalar_bound_unstable d r hr i w)

private theorem stableBCF_add {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w v : Ici Y →ᵇ E) :
    stableBCF d r hr i (w + v) = stableBCF d r hr i w + stableBCF d r hr i v := by
  ext y
  change (∫ s in Y..(y : ℝ), Real.exp (-r * ((y : ℝ) - s)) * forcing d (w + v) s i) = _
  simp_rw [forcing_add, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (scalar_int_stable d r hr i w y)
    (scalar_int_stable d r hr i v y)

private theorem unstableBCF_add {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w v : Ici Y →ᵇ E) :
    unstableBCF d r hr i (w + v) = unstableBCF d r hr i w + unstableBCF d r hr i v := by
  ext y
  change -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-r * (s - (y : ℝ))) * forcing d (w + v) s i) = _
  simp_rw [forcing_add, Pi.add_apply, mul_add]
  rw [integral_add (scalar_int_unstable d r hr i w y) (scalar_int_unstable d r hr i v y)]
  simp only [BoundedContinuousFunction.add_apply]
  change -(_ + _) = -_ + -_
  ring

private theorem stableBCF_smul {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (c : ℝ) (w : Ici Y →ᵇ E) :
    stableBCF d r hr i (c • w) = c • stableBCF d r hr i w := by
  ext y
  change (∫ s in Y..(y : ℝ), Real.exp (-r * ((y : ℝ) - s)) * forcing d (c • w) s i) = _
  simp_rw [forcing_smul, Pi.smul_apply, smul_eq_mul]
  have he : (fun s : ℝ => Real.exp (-r * ((y : ℝ) - s)) * (c * forcing d w s i)) =
      fun s => c * (Real.exp (-r * ((y : ℝ) - s)) * forcing d w s i) := by
    funext s
    ring
  rw [he, intervalIntegral.integral_const_mul]
  rfl

private theorem unstableBCF_smul {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (c : ℝ) (w : Ici Y →ᵇ E) :
    unstableBCF d r hr i (c • w) = c • unstableBCF d r hr i w := by
  ext y
  change -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-r * (s - (y : ℝ))) * forcing d (c • w) s i) = _
  simp_rw [forcing_smul, Pi.smul_apply, smul_eq_mul]
  have he : (fun s : ℝ => Real.exp (-r * (s - (y : ℝ))) * (c * forcing d w s i)) =
      fun s => c * (Real.exp (-r * (s - (y : ℝ))) * forcing d w s i) := by
    funext s
    ring
  rw [he, integral_const_mul]
  simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
  change -(c * _) = c * (-_)
  ring

private theorem norm_stableBCF_le {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) :
    ‖stableBCF d r hr i w‖ ≤ (d.C * Real.exp (-d.γ * Y) / r) * ‖w‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (div_nonneg (mul_nonneg d.C_nonneg (Real.exp_pos _).le) hr.le) (norm_nonneg w))).mpr
  exact scalar_bound_stable d r hr i w

private theorem norm_unstableBCF_le {Y : ℝ} (d : Data Y) (r : ℝ) (hr : 0 < r)
    (i : Fin 4) (w : Ici Y →ᵇ E) :
    ‖unstableBCF d r hr i w‖ ≤ (d.C * Real.exp (-d.γ * Y) / r) * ‖w‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (div_nonneg (mul_nonneg d.C_nonneg (Real.exp_pos _).le) hr.le) (norm_nonneg w))).mpr
  exact scalar_bound_unstable d r hr i w

@[expose] noncomputable def stableOperator {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) : (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := stableBCF d r hr i
      map_add' := by exact stableBCF_add d r hr i
      map_smul' := by exact stableBCF_smul d r hr i }
    (d.C * Real.exp (-d.γ * Y) / r) (by exact norm_stableBCF_le d r hr i)

@[expose] noncomputable def unstableOperator {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) : (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := unstableBCF d r hr i
      map_add' := by exact unstableBCF_add d r hr i
      map_smul' := by exact unstableBCF_smul d r hr i }
    (d.C * Real.exp (-d.γ * Y) / r) (by exact norm_unstableBCF_le d r hr i)

private theorem norm_stableOperator_le {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    ‖stableOperator d r hr i‖ ≤ d.C * Real.exp (-d.γ * Y) / r := by
  exact ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg d.C_nonneg (Real.exp_pos _).le) hr.le) (norm_stableBCF_le d r hr i)

private theorem norm_unstableOperator_le {Y : ℝ} (d : Data Y)
    (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    ‖unstableOperator d r hr i‖ ≤ d.C * Real.exp (-d.γ * Y) / r := by
  exact ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg d.C_nonneg (Real.exp_pos _).le) hr.le) (norm_unstableBCF_le d r hr i)

@[expose] noncomputable def assemble {Y : ℝ} :
    (Fin 4 → (Ici Y →ᵇ ℝ)) →L[ℝ] (Ici Y →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun V => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y i => V i y) (continuous_pi (fun i => (V i).continuous)) ‖V‖
        (fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr
          (fun i => ((V i).norm_coe_le_norm y).trans (norm_le_pi_norm V i)))
      map_add' := fun V W => by ext y i; rfl
      map_smul' := fun c V => by ext y i; rfl }
    1 (by
      intro V
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg V)).mpr
      intro y
      change ‖(fun i : Fin 4 => V i y)‖ ≤ ‖V‖
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr
        (fun i => ((V i).norm_coe_le_norm y).trans (norm_le_pi_norm V i)))

private theorem norm_assemble_le {Y : ℝ} : ‖assemble (Y := Y)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro V
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg V)).mpr
  intro y
  change ‖(fun i : Fin 4 => V i y)‖ ≤ ‖V‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr
    (fun i => ((V i).norm_coe_le_norm y).trans (norm_le_pi_norm V i))

@[expose] noncomputable def rows {Y : ℝ} (d : Data Y) :
    Fin 4 → ((Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ ℝ)) :=
  ![stableOperator d (d.m 0 - d.μ) (stable_rate_pos d 0) 0,
    stableOperator d (d.m 1 - d.μ) (stable_rate_pos d 1) 1,
    unstableOperator d (d.m 0 + d.μ) (unstable_rate_pos d 0) 2,
    unstableOperator d (d.m 1 + d.μ) (unstable_rate_pos d 1) 3]

/-- The literal normalized coarse LP linear map on one actual four-vector
BCF space, constructed after convergence, C0, boundedness and linearity. -/
@[expose] noncomputable def linearPart {Y : ℝ} (d : Data Y) :
    (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ E) :=
  assemble.comp (ContinuousLinearMap.pi (rows d))

/-- Complete literal coordinate formula at every valid datum and ray point. -/
theorem linearPart_apply {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) (y : Ici Y) :
    linearPart d w y =
      ![∫ s in Y..(y : ℝ), Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - s)) * forcing d w s 0,
        ∫ s in Y..(y : ℝ), Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - s)) * forcing d w s 1,
        -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m 0 + d.μ) * (s - (y : ℝ))) * forcing d w s 2),
        -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-(d.m 1 + d.μ) * (s - (y : ℝ))) * forcing d w s 3)] := by
  ext i
  fin_cases i <;> rfl

private theorem quotient_stable_le {Y : ℝ} (d : Data Y) (i : Fin 2) :
    d.C * Real.exp (-d.γ * Y) / (d.m i - d.μ) ≤ bound d := by
  have hmin : min (d.m 0) (d.m 1) ≤ d.m i := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hnum : 0 ≤ d.C * Real.exp (-d.γ * Y) := mul_nonneg d.C_nonneg (Real.exp_pos _).le
  calc
    _ ≤ d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) - d.μ) :=
      div_le_div_of_nonneg_left hnum (stable_floor_pos d) (sub_le_sub_right hmin _)
    _ ≤ d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) - d.μ) +
        d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) + d.μ) :=
      le_add_of_nonneg_right (div_nonneg hnum (unstable_floor_pos d).le)
    _ = bound d := by unfold bound; ring

private theorem quotient_unstable_le {Y : ℝ} (d : Data Y) (i : Fin 2) :
    d.C * Real.exp (-d.γ * Y) / (d.m i + d.μ) ≤ bound d := by
  have hmin : min (d.m 0) (d.m 1) ≤ d.m i := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hnum : 0 ≤ d.C * Real.exp (-d.γ * Y) := mul_nonneg d.C_nonneg (Real.exp_pos _).le
  calc
    _ ≤ d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) + d.μ) :=
      div_le_div_of_nonneg_left hnum (unstable_floor_pos d) (by linarith only [hmin])
    _ ≤ d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) - d.μ) +
        d.C * Real.exp (-d.γ * Y) / (min (d.m 0) (d.m 1) + d.μ) :=
      le_add_of_nonneg_left (div_nonneg hnum (stable_floor_pos d).le)
    _ = bound d := by unfold bound; ring

/-- Actual source coarse norm bound, with no assumed output/operator estimate. -/
theorem norm_linearPart_le {Y : ℝ} (d : Data Y) : ‖linearPart d‖ ≤ bound d := by
  have hrows : ∀ i : Fin 4, ‖rows d i‖ ≤ bound d := by
    intro i
    fin_cases i
    · exact (norm_stableOperator_le d _ _ 0).trans (quotient_stable_le d 0)
    · exact (norm_stableOperator_le d _ _ 1).trans (quotient_stable_le d 1)
    · exact (norm_unstableOperator_le d _ _ 2).trans (quotient_unstable_le d 0)
    · exact (norm_unstableOperator_le d _ _ 3).trans (quotient_unstable_le d 1)
  calc
    ‖linearPart d‖ ≤ ‖assemble‖ * ‖ContinuousLinearMap.pi (rows d)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖assemble‖ * bound d := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_pi_le_of_le hrows (bound_nonneg d))
      (ContinuousLinearMap.opNorm_nonneg _)
    _ ≤ 1 * bound d := mul_le_mul_of_nonneg_right norm_assemble_le (bound_nonneg d)
    _ = _ := one_mul _

private theorem homogeneous_value_bound {Y : ℝ} (d : Data Y) (u : S) (y : Ici Y) :
    ‖(![Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - Y)) * u 0,
        Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - Y)) * u 1, 0, 0] : E)‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro i
  have hExp (j : Fin 2) : Real.exp (-(d.m j - d.μ) * ((y : ℝ) - Y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (stable_rate_pos d j).le) (sub_nonneg.mpr y.property))
  fin_cases i
  · change ‖Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - Y)) * u 0‖ ≤ ‖u‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (hExp 0) (abs_nonneg _)).trans
      (by simpa only [one_mul, Real.norm_eq_abs] using norm_le_pi_norm u 0)
  · change ‖Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - Y)) * u 1‖ ≤ ‖u‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (hExp 1) (abs_nonneg _)).trans
      (by simpa only [one_mul, Real.norm_eq_abs] using norm_le_pi_norm u 1)
  · change ‖(0 : ℝ)‖ ≤ ‖u‖
    simpa only [norm_zero] using norm_nonneg u
  · change ‖(0 : ℝ)‖ ≤ ‖u‖
    simpa only [norm_zero] using norm_nonneg u

@[expose] noncomputable def homogeneousBCF {Y : ℝ} (d : Data Y) (u : S) :
    Ici Y →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ![Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - Y)) * u 0,
      Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - Y)) * u 1, 0, 0])
    (by fun_prop) ‖u‖ (by exact homogeneous_value_bound d u)

/-- Actual homogeneous stable-data map, with the same normalized BCF carrier. -/
@[expose] noncomputable def homogeneous {Y : ℝ} (d : Data Y) : S →L[ℝ] (Ici Y →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := homogeneousBCF d
      map_add' := fun u v => by ext y i; fin_cases i <;> simp [homogeneousBCF, mul_add]
      map_smul' := fun c u => by ext y i; fin_cases i <;>
        simp [homogeneousBCF, smul_eq_mul, mul_left_comm] }
    1 (by
      intro u
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr
      exact homogeneous_value_bound d u)

theorem homogeneous_apply {Y : ℝ} (d : Data Y) (u : S) (y : Ici Y) :
    homogeneous d u y =
      ![Real.exp (-(d.m 0 - d.μ) * ((y : ℝ) - Y)) * u 0,
        Real.exp (-(d.m 1 - d.μ) * ((y : ℝ) - Y)) * u 1, 0, 0] := rfl

theorem norm_homogeneous_le {Y : ℝ} (d : Data Y) : ‖homogeneous d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr
  exact homogeneous_value_bound d u

theorem homogeneous_at_cutoff {Y : ℝ} (d : Data Y) (u : S) :
    homogeneous d u ⟨Y, le_rfl⟩ = ![u 0, u 1, 0, 0] := by
  rw [homogeneous_apply]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul]

theorem linearPart_stable_at_cutoff {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) :
    linearPart d w ⟨Y, le_rfl⟩ 0 = 0 ∧ linearPart d w ⟨Y, le_rfl⟩ 1 = 0 := by
  constructor <;> simp [linearPart_apply]

end GiantVortex.CoarseLP

end
