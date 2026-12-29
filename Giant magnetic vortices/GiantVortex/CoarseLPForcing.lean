module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary data and actual forcing for the coarse four-state LP operator.
Original coefficients need continuity only on their actual closed ray.
There are no output, integral, continuity-of-output, operator or solution fields. -/

public section

open Set
open scoped BoundedContinuousFunction

namespace GiantVortex.CoarseLP

local notation "E" => (Fin 4 → ℝ)

/-- Exactly the generic rates and actual coefficient assumptions. The full
four-state BCF carrier will be independent of mu, including mu=0. -/
structure Data (Y : ℝ) where
  m : Fin 2 → ℝ
  μ : ℝ
  γ : ℝ
  C : ℝ
  R : ℝ → (E →L[ℝ] E)
  mu_nonneg : 0 ≤ μ
  mu_lt : ∀ i : Fin 2, μ < m i
  gamma_pos : 0 < γ
  C_nonneg : 0 ≤ C
  continuousOn_R : ContinuousOn R (Ici Y)
  norm_R_le : ∀ s ∈ Ici Y, ‖R s‖ ≤ C * Real.exp (-γ * s)

/-- Positive physical rates are a consequence of the actual allowed weight. -/
theorem rate_pos {Y : ℝ} (d : Data Y) (i : Fin 2) : 0 < d.m i :=
  lt_of_le_of_lt d.mu_nonneg (d.mu_lt i)

theorem stable_rate_pos {Y : ℝ} (d : Data Y) (i : Fin 2) : 0 < d.m i - d.μ :=
  sub_pos.mpr (d.mu_lt i)

theorem unstable_rate_pos {Y : ℝ} (d : Data Y) (i : Fin 2) : 0 < d.m i + d.μ :=
  add_pos_of_pos_of_nonneg (rate_pos d i) d.mu_nonneg

private theorem continuous_right_retraction (Y : ℝ) : Continuous (projIci Y : ℝ → Ici Y) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left Y s)

/-- Explicit real realization of the vector forcing. Only the BCF input is
retracted. Original R is evaluated at the actual real time, not extended or
assumed continuous outside the ray. -/
@[expose] noncomputable def forcing {Y : ℝ} (d : Data Y)
    (w : Ici Y →ᵇ E) (s : ℝ) : E :=
  d.R s (w (projIci Y s))

/-- Exact source forcing at every genuine ray point. -/
theorem forcing_eq_on_ray {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (s : ℝ) (hs : Y ≤ s) : forcing d w s = d.R s (w ⟨s, hs⟩) := by
  rw [forcing, projIci_of_mem (a := Y) (x := s) hs]

/-- Actual forcing continuity is produced only on the original coefficient
domain; no global coefficient/forcing continuity premise is inserted. -/
theorem continuousOn_forcing {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E) :
    ContinuousOn (forcing d w) (Ici Y) := by
  have hw : Continuous (fun s : ℝ => w (projIci Y s)) :=
    w.continuous.comp (continuous_right_retraction Y)
  exact d.continuousOn_R.clm_apply hw.continuousOn

/-- All four actual scalar forcings are continuous on the same closed ray. -/
theorem continuousOn_forcing_coord {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (i : Fin 4) : ContinuousOn (fun s => forcing d w s i) (Ici Y) := by
  have hc := (continuousOn_forcing d w).domRestrict
  exact continuousOn_iff_continuous_domRestrict.mpr ((continuous_apply i).comp hc)

/-- The actual coefficient envelope and BCF norm produce the vector forcing
bound. No forcing bound or analytic output is a field of Data. -/
theorem norm_forcing_le {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (s : ℝ) (hs : Y ≤ s) :
    ‖forcing d w s‖ ≤ d.C * ‖w‖ * Real.exp (-d.γ * s) := by
  calc
    ‖forcing d w s‖ ≤ ‖d.R s‖ * ‖w (projIci Y s)‖ := (d.R s).le_opNorm _
    _ ≤ (d.C * Real.exp (-d.γ * s)) * ‖w‖ :=
      mul_le_mul (d.norm_R_le s hs) (w.norm_coe_le_norm _)
        (norm_nonneg _) (mul_nonneg d.C_nonneg (Real.exp_pos _).le)
    _ = _ := by ring

/-- Every source coordinate has the same derived envelope, with one BCF norm. -/
theorem abs_forcing_coord_le {Y : ℝ} (d : Data Y) (w : Ici Y →ᵇ E)
    (i : Fin 4) (s : ℝ) (hs : Y ≤ s) :
    |forcing d w s i| ≤ d.C * ‖w‖ * Real.exp (-d.γ * s) := by
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (forcing d w s) i).trans (norm_forcing_le d w s hs)

theorem forcing_add {Y : ℝ} (d : Data Y) (w v : Ici Y →ᵇ E) :
    forcing d (w + v) = fun s => forcing d w s + forcing d v s := by
  funext s
  simp only [forcing, BoundedContinuousFunction.add_apply, map_add]

theorem forcing_smul {Y : ℝ} (d : Data Y) (c : ℝ) (w : Ici Y →ᵇ E) :
    forcing d (c • w) = fun s => c • forcing d w s := by
  funext s
  simp only [forcing, BoundedContinuousFunction.smul_apply, map_smul]

end GiantVortex.CoarseLP

end
