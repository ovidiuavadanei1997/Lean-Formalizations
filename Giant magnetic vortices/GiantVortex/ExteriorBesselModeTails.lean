module

public import GiantVortex.ExteriorBesselModeBounds
public import GiantVortex.AffineExponentialTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Absolute convergence of the two separate Bessel mode tails. Constants here
may depend on the fixed radius; uniform operator bounds use the kernel estimates. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

/-- A radial affine factor preserves absolute exponential-tail integrability. -/
theorem radial_exponential_tail_integrable {R c Y : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) :
    IntegrableOn (fun t : ℝ => (R + t) * Real.exp (-c * t)) (Ici Y) := by
  have h₀ := shifted_exponential_tail_integrable (y := Y) hc
  have h₁ := weighted_exponential_tail_integrable hc hY
  have hi := ((h₀.const_mul R).add h₁).const_mul (Real.exp (-c * Y))
  apply (integrableOn_Ici_iff_integrableOn_Ioi (f :=
    fun t : ℝ => (R + t) * Real.exp (-c * t))).mpr
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
  intro t _
  change Real.exp (-c * Y) *
    (R * Real.exp (-c * (t - Y)) + t * Real.exp (-c * (t - Y))) = _
  rw [← add_mul, ← mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- A source with a strict exponential surplus makes either separate mode tail
absolutely convergent; radius-dependent constants are used only for convergence. -/
theorem mode_forcing_tail_integrable {R q c Y M D : ℝ} {v F : ℝ → ℝ}
    (hR : 1 ≤ R) (hc : 0 < c) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hv : ContinuousOn v (Ici Y)) (hF : ContinuousOn F (Ici Y))
    (hvb : ∀ t ∈ Ici Y, |v t| ≤ M * Real.exp (q * (R + t)))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ D * Real.exp (-(q + c) * t)) :
    IntegrableOn (fun t => (R + t) * v t * F t) (Ici Y) := by
  have hmajor := (radial_exponential_tail_integrable (R := R) hc hY).const_mul
    (M * D * Real.exp (q * R))
  apply Integrable.mono hmajor
    ((((continuous_const.add continuous_id).continuousOn.mul hv).mul hF).aestronglyMeasurable
      measurableSet_Ici)
  filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
  have hRt : 0 ≤ R + t := add_nonneg (zero_le_one.trans hR) (hY.trans ht)
  have hprod := mul_le_mul (hvb t ht) (hFb t ht) (abs_nonneg _)
    (mul_nonneg hM (Real.exp_pos _).le)
  have hexp : Real.exp (q * (R + t)) * Real.exp (-(q + c) * t) =
      Real.exp (q * R) * Real.exp (-c * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM hD) (Real.exp_pos _).le)
      (mul_nonneg hRt (Real.exp_pos _).le))]
  calc
    |(R + t) * v t * F t| = (R + t) * (|v t| * |F t|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hRt, mul_assoc]
    _ ≤ (R + t) * (M * Real.exp (q * (R + t)) *
        (D * Real.exp (-(q + c) * t))) := mul_le_mul_of_nonneg_left hprod hRt
    _ = (M * D * Real.exp (q * R)) * ((R + t) * Real.exp (-c * t)) := by
      calc
        _ = M * D * (R + t) *
            (Real.exp (q * (R + t)) * Real.exp (-(q + c) * t)) := by ring
        _ = _ := by rw [hexp]; ring

/-- Both separate translated Bessel mode tails are integrable before taking
their Green combination. No sharp solution norm or tail representation is assumed. -/
theorem normalized_mode_tails_integrable {R Y c A : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {F : ℝ → ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y)
    (hqR : 1 ≤ (q : ℝ) * R) (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici Y))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + c) * t)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * (R + z))
    IntegrableOn (fun t => (R + t) * f t * F t) (Ici Y) ∧
      IntegrableOn (fun t => (R + t) * g t * F t) (Ici Y) := by
  intro f g
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rate_mode_envelopes (q : ℝ) q.property
  have hv1 (t : ℝ) (ht : t ∈ Ici Y) : 1 ≤ R + t :=
    hR.trans (le_add_of_nonneg_right (hY.trans ht))
  have harg (t : ℝ) (ht : t ∈ Ici Y) : 1 ≤ (q : ℝ) * (R + t) :=
    hqR.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hY.trans ht)) q.property.le)
  have hb (t : ℝ) (ht : t ∈ Ici Y) :
      |f t| ≤ D * Real.exp ((q : ℝ) * (R + t)) ∧
      |g t| ≤ D * Real.exp ((q : ℝ) * (R + t)) := by
    let v : Ioi (0 : ℝ) := ⟨R + t, zero_lt_one.trans_le (hv1 t ht)⟩
    obtain ⟨h0, h1, _, _, hI⟩ := hbound q v le_rfl (harg t ht)
    have hdecay : |f t| ≤ D * Real.exp (-(q : ℝ) * (R + t)) / Real.sqrt (R + t) := by
      fin_cases ν
      · simpa only [f, v, pow_zero, one_mul, K_zero_eq_integral] using h0
      · simpa only [f, v, pow_one, K_one_eq_integral] using h1
    have hdenom (e : ℝ) : D * Real.exp e / Real.sqrt (R + t) ≤ D * Real.exp e :=
      div_le_self (mul_nonneg hD.le (Real.exp_pos _).le)
        (Real.one_le_sqrt.mpr (hv1 t ht))
    refine ⟨(hdecay.trans (hdenom _)).trans ?_, ?_⟩
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD.le
      have hpos := zero_lt_one.trans_le (harg t ht)
      linarith only [hpos]
    · exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hI ν.val)).trans (hdenom _)
  have hcf : ContinuousOn f (Ici Y) := by
    intro t ht
    exact ((HyperbolicLaplace.hasDerivAt_moment
      (zero_lt_one.trans_le (harg t ht)) ν.val).comp t
      (((hasDerivAt_id t).const_add R).const_mul (q : ℝ))).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Ici Y) := by
    intro t _
    exact ((hasDerivAt_I ν.val ((q : ℝ) * (R + t))).comp t
      (((hasDerivAt_id t).const_add R).const_mul (q : ℝ))).continuousAt.continuousWithinAt
  exact ⟨mode_forcing_tail_integrable hR hc hY hD.le hA hcf hF
      (fun t ht => (hb t ht).1) hFb,
    mode_forcing_tail_integrable hR hc hY hD.le hA hcg hF
      (fun t ht => (hb t ht).2) hFb⟩

/-- The literal translated modes are continuous throughout the closed positive ray. -/
theorem normalized_modes_continuousOn {R Y : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) (hR : 0 < R) (hY : 0 ≤ Y) :
    ContinuousOn (fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)) (Ici Y) ∧
    ContinuousOn (fun z => I ν.val ((q : ℝ) * (R + z))) (Ici Y) := by
  constructor
  · intro t ht
    exact ((HyperbolicLaplace.hasDerivAt_moment
      (mul_pos q.property (add_pos_of_pos_of_nonneg hR (hY.trans ht))) ν.val).comp t
      (((hasDerivAt_id t).const_add R).const_mul (q : ℝ))).continuousAt.continuousWithinAt
  · intro t _
    exact ((hasDerivAt_I ν.val ((q : ℝ) * (R + t))).comp t
      (((hasDerivAt_id t).const_add R).const_mul (q : ℝ))).continuousAt.continuousWithinAt

end GiantVortex.ModifiedBessel
end
