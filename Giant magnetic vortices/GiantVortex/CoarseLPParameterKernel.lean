module

public import GiantVortex.CoarseLPOperator
public import GiantVortex.CoarseLPParameterTails
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual finite-kernel comparison and compact-fiber uniformity for the
EXISTING coarse LP maps. Only the input BCF is retracted; every coefficient
in a consumed integral is evaluated at its original ray time. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLPParameterKernel

local notation "E" => (Fin 4 → ℝ)

private theorem continuous_retraction (Y : ℝ) : Continuous (projIci Y : ℝ → Ici Y) :=
  (continuous_const.max continuous_id).subtype_mk (fun _ => le_max_left _ _)

/-- An actual finite integral difference is controlled by the operator-norm
kernel difference acting on the SAME arbitrary BCF input at the SAME time.
The finite integrability conclusions are proved from coefficient continuity. -/
theorem interval_difference_le {Y a b y lam nu ρ : ℝ}
    (d e : CoarseLP.Data Y) (w : Ici Y →ᵇ E) (i : Fin 4)
    (hYa : Y ≤ a) (hab : a ≤ b)
    (hKernel : ∀ s ∈ Icc a b,
      ‖Real.exp (lam * (y - s)) • d.R s - Real.exp (nu * (y - s)) • e.R s‖ ≤ ρ) :
    |(∫ s in a..b, Real.exp (lam * (y - s)) * CoarseLP.forcing d w s i) -
        ∫ s in a..b, Real.exp (nu * (y - s)) * CoarseLP.forcing e w s i| ≤
      ρ * (b - a) * ‖w‖ := by
  have hd : IntervalIntegrable
      (fun s : ℝ => Real.exp (lam * (y - s)) * CoarseLP.forcing d w s i) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((by fun_prop : Continuous (fun s : ℝ => Real.exp (lam * (y - s)))).continuousOn.mul
        ((CoarseLP.continuousOn_forcing_coord d w i).mono
          (fun _ hs => hYa.trans hs.1)))
  have he : IntervalIntegrable
      (fun s : ℝ => Real.exp (nu * (y - s)) * CoarseLP.forcing e w s i) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((by fun_prop : Continuous (fun s : ℝ => Real.exp (nu * (y - s)))).continuousOn.mul
        ((CoarseLP.continuousOn_forcing_coord e w i).mono
          (fun _ hs => hYa.trans hs.1)))
  have hPoint (s : ℝ) (hs : s ∈ Icc a b) :
      ‖Real.exp (lam * (y - s)) * CoarseLP.forcing d w s i -
        Real.exp (nu * (y - s)) * CoarseLP.forcing e w s i‖ ≤ ρ * ‖w‖ := by
    let K : E →L[ℝ] E :=
      Real.exp (lam * (y - s)) • d.R s - Real.exp (nu * (y - s)) • e.R s
    have hEq : Real.exp (lam * (y - s)) * CoarseLP.forcing d w s i -
        Real.exp (nu * (y - s)) * CoarseLP.forcing e w s i =
        (K (w (projIci Y s))) i := by rfl
    rw [hEq]
    exact (norm_le_pi_norm (K (w (projIci Y s))) i).trans
      (((K.le_opNorm _).trans
        (mul_le_mul (hKernel s hs) (w.norm_coe_le_norm _)
          (norm_nonneg _) ((norm_nonneg K).trans (hKernel s hs)))))
  rw [← intervalIntegral.integral_sub hd he, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b)
    (f := fun s : ℝ => Real.exp (lam * (y - s)) * CoarseLP.forcing d w s i -
      Real.exp (nu * (y - s)) * CoarseLP.forcing e w s i)
    (C := ρ * ‖w‖) (fun s hs => hPoint s (by
      have hs' : s ∈ Ioc a b := by simpa only [uIoc_of_le hab] using hs
      exact ⟨hs'.1.le, hs'.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h.trans_eq (by ring)

/-- Joint continuity of the genuine coefficient and rate gives one parameter
neighborhood for the whole compact real rectangle. No local compactness of
the parameter space, output continuity or moving-evaluation norm limit occurs. -/
theorem eventually_kernel_on_rectangle {A : Type*} [MetricSpace A] {Y : ℝ}
    (d : A → CoarseLP.Data Y) (lam : A → ℝ) (hlam : Continuous lam)
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ)))
    (b : A) (L N ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 b, ∀ z ∈ Icc Y L ×ˢ Icc Y N,
      ‖Real.exp (lam a * (z.1 - z.2)) • (d a).R z.2 -
        Real.exp (lam b * (z.1 - z.2)) • (d b).R z.2‖ < ε := by
  let K : A → (ℝ × ℝ) → (E →L[ℝ] E) := fun a z =>
    Real.exp (lam a * (z.1 - z.2)) • (d a).R ((projIci Y z.2 : Ici Y) : ℝ)
  have hK : Continuous K.uncurry := by
    have hRate : Continuous (fun z : A × (ℝ × ℝ) =>
        Real.exp (lam z.1 * (z.2.1 - z.2.2))) := by fun_prop
    have hCoeff : Continuous (fun z : A × (ℝ × ℝ) =>
        (d z.1).R ((projIci Y z.2.2 : Ici Y) : ℝ)) :=
      hR.comp (continuous_fst.prodMk
        ((continuous_retraction Y).comp (continuous_snd.comp continuous_snd)))
    exact hRate.smul hCoeff
  have hRect : IsCompact (Icc Y L ×ˢ Icc Y N) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨v, hv, hsmall⟩ := hRect.mem_uniformity_of_prod
    (s := (univ : Set A)) (f := K) hK.continuousOn (mem_univ b)
    (Metric.dist_mem_uniformity hε)
  have hv' : v ∈ 𝓝 b := by simpa only [nhdsWithin_univ] using hv
  filter_upwards [hv'] with a ha z hz
  have h := hsmall a ha z hz
  change dist (K a z) (K b z) < ε at h
  rw [dist_eq_norm (K a z) (K b z)] at h
  simpa only [K, projIci_of_mem (a := Y) hz.2.1] using h

/-- The actual stable scalar response has the published uniform output tail,
with arbitrary input norm and its two derived common rate margins. -/
theorem stable_value_le {Y δ γ C : ℝ}
    (d : CoarseLP.Data Y) (r : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r)
    (hγ : d.γ = γ) (hC : d.C = C)
    (w : Ici Y →ᵇ E) (i : Fin 4) (y : Ici Y) :
    ‖∫ s in Y..(y : ℝ), Real.exp (-r * ((y : ℝ) - s)) * CoarseLP.forcing d w s i‖ ≤
      ((C / γ) * Real.exp (-γ * Y) * Real.exp (-δ * ((y : ℝ) - Y) / 2) +
        (C / δ) * Real.exp (-γ * ((y : ℝ) + Y) / 2)) * ‖w‖ := by
  have h := (CoarseLPParameterTails.stable_midpoint_bound hδ hδr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (CoarseLP.continuousOn_forcing_coord d w i)
    (fun s hs => CoarseLP.abs_forcing_coord_le d w i s hs) y.property).2
  rw [Real.norm_eq_abs]
  exact h.trans_eq (by rw [hγ, hC]; ring)

/-- The true unstable response converges and has its common-margin output
bound; no integrability premise or output bound is supplied. -/
theorem unstable_value_le {Y η γ C : ℝ}
    (d : CoarseLP.Data Y) (r : ℝ) (hη : 0 < η) (hηr : η ≤ r)
    (hγ : d.γ = γ) (hC : d.C = C)
    (w : Ici Y →ᵇ E) (i : Fin 4) (y : Ici Y) :
    IntegrableOn (fun s : ℝ => Real.exp (-r * (s - (y : ℝ))) * CoarseLP.forcing d w s i)
      (Ici (y : ℝ)) ∧
    ‖-(∫ s : ℝ in Ici (y : ℝ),
        Real.exp (-r * (s - (y : ℝ))) * CoarseLP.forcing d w s i)‖ ≤
      (C * Real.exp (-γ * (y : ℝ)) / (η + γ)) * ‖w‖ := by
  have hr : 0 < r := lt_of_lt_of_le hη hηr
  obtain ⟨hi, hb⟩ := CoarseLPScalar.unstable_response_bounds hr d.gamma_pos
    (mul_nonneg d.C_nonneg (norm_nonneg w)) (CoarseLP.continuousOn_forcing_coord d w i)
    (fun s hs => CoarseLP.abs_forcing_coord_le d w i s hs) (y : ℝ) y.property
  refine ⟨hi, ?_⟩
  rw [Real.norm_eq_abs]
  calc
    _ ≤ d.C * ‖w‖ * Real.exp (-d.γ * (y : ℝ)) / (r + d.γ) := hb
    _ ≤ d.C * ‖w‖ * Real.exp (-d.γ * (y : ℝ)) / (η + d.γ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg d.C_nonneg (norm_nonneg w)) (Real.exp_pos _).le)
        (add_pos hη d.gamma_pos) (by linarith only [hηr])
    _ = _ := by rw [hγ, hC]; ring

end GiantVortex.CoarseLPParameterKernel

end
