module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A literal finite-mass Volterra integral on a left ray. -/

public section

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateVolterraOperator

@[expose] noncomputable def extend (c : ℝ) (f : Iic c →ᵇ ℝ) (t : ℝ) : ℝ :=
  f ⟨min t c, min_le_right t c⟩

theorem continuous_extend (c : ℝ) (f : Iic c →ᵇ ℝ) : Continuous (extend c f) :=
  f.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)

theorem norm_extend_le (c : ℝ) (f : Iic c →ᵇ ℝ) (t : ℝ) :
    ‖extend c f t‖ ≤ ‖f‖ := f.norm_coe_le_norm _

@[expose] noncomputable def cumulativeMass (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ in Iic x, h t

theorem cumulativeMass_nonneg {h : ℝ → ℝ} {c x : ℝ}
    (h0 : ∀ t ≤ c, 0 ≤ h t) (hx : x ≤ c) : 0 ≤ cumulativeMass h x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  exact h0 t (ht.trans hx)

theorem cumulativeMass_mono {h : ℝ → ℝ} {c x y : ℝ}
    (hi : IntegrableOn h (Iic c)) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hxy : x ≤ y) (hy : y ≤ c) : cumulativeMass h x ≤ cumulativeMass h y := by
  apply setIntegral_mono_set (hi.mono_set (Iic_subset_Iic.mpr hy))
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact h0 t (ht.trans hy)
  · exact ae_of_all _ (fun t ht => ht.trans hxy)

theorem cumulativeMass_tendsto (h : ℝ → ℝ) :
    Tendsto (cumulativeMass h) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id

@[expose] noncomputable def value (c : ℝ) (K : ℝ → ℝ → ℝ)
    (f : Iic c →ᵇ ℝ) (x : Iic c) : ℝ :=
  ∫ t : ℝ in Iic c, K x t * extend c f t

theorem integrand_integrable {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) (x : Iic c) :
    IntegrableOn (fun t => K x t * extend c f t) (Iic c) := by
  refine (hi.mul_const ‖f‖).mono' ?_ ?_
  · exact (((hK.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_extend c f)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [norm_mul]
    exact mul_le_mul (hb x x.property t ht) (norm_extend_le c f t)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hb x x.property t ht))

theorem value_continuous {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) : Continuous (value c K f) := by
  refine continuous_of_dominated (μ := volume.restrict (Iic c))
    (bound := fun t => h t * ‖f‖) ?_ ?_ (hi.mul_const ‖f‖) ?_
  · intro x
    exact (integrand_integrable hK hi hb f x).aestronglyMeasurable
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [norm_mul]
    exact mul_le_mul (hb x x.property t ht) (norm_extend_le c f t)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hb x x.property t ht))
  · exact ae_of_all _ (fun t =>
      (hK.comp (continuous_subtype_val.prodMk continuous_const)).mul continuous_const)

theorem norm_value_le {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) (x : Iic c) :
    ‖value c K f x‖ ≤ cumulativeMass h c * ‖f‖ := by
  rw [value, cumulativeMass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const ‖f‖)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [norm_mul]
  exact mul_le_mul (hb x x.property t ht) (norm_extend_le c f t)
    (norm_nonneg _) (le_trans (norm_nonneg _) (hb x x.property t ht))

@[expose] noncomputable def output {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) : Iic c →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (value c K f)
    (value_continuous hK hi hb f) (cumulativeMass h c * ‖f‖)
    (norm_value_le hi hb f)

theorem norm_output_le {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) : ‖output hK hi hb f‖ ≤ cumulativeMass h c * ‖f‖ := by
  have h0 : 0 ≤ cumulativeMass h c := cumulativeMass_nonneg
    (fun t ht => (norm_nonneg (K c t)).trans (hb c le_rfl t ht)) le_rfl
  apply (BoundedContinuousFunction.norm_le (mul_nonneg h0 (norm_nonneg f))).2
  exact norm_value_le hi hb f

@[expose] noncomputable def linearMap {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t) :
    (Iic c →ᵇ ℝ) →ₗ[ℝ] (Iic c →ᵇ ℝ) where
  toFun := output hK hi hb
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    intro x
    change (∫ t in Iic c, K x t * (extend c f t + extend c g t)) = _
    simp_rw [mul_add]
    exact integral_add (integrand_integrable hK hi hb f x)
      (integrand_integrable hK hi hb g x)
  map_smul' a f := by
    apply BoundedContinuousFunction.ext
    intro x
    change (∫ t in Iic c, K x t * (a * extend c f t)) =
      a * ∫ t in Iic c, K x t * extend c f t
    simp_rw [mul_left_comm (K x _) a]
    exact integral_const_mul a _

@[expose] noncomputable def operator {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t) :
    (Iic c →ᵇ ℝ) →L[ℝ] (Iic c →ᵇ ℝ) :=
  (linearMap hK hi hb).mkContinuous (cumulativeMass h c) (norm_output_le hK hi hb)

theorem operator_apply {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (f : Iic c →ᵇ ℝ) (x : Iic c) :
    operator hK hi hb f x = ∫ t in Iic c, K x t * extend c f t := rfl

theorem value_eq_triangle {c : ℝ} {K : ℝ → ℝ → ℝ}
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (f : Iic c →ᵇ ℝ) (x : Iic c) :
    value c K f x = ∫ t in Iic (x : ℝ), K x t * extend c f t := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    (Iic_subset_Iic.mpr x.property)
  intro t ht
  rw [hz x x.property t (lt_of_not_ge ht.2), zero_mul]

end GiantVortex.PrivateVolterraOperator

end
