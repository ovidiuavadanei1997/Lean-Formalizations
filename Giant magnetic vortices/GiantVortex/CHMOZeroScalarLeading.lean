module

public import GiantVortex.CHMOGermUniqueness
import GiantVortex.CHMOGaugePositivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zero scalar leading-coefficient shooting comparison

For a supplied genuine left germ with scalar coefficient zero and magnetic
coefficient positive, the actual scalar forcing is positive sufficiently far
left. Convergent positive sinh and cosh integrals then give both strict scalar
inequalities. No second asymptotic coefficient or shooting-set premise is used.
-/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace GiantVortex.CHMO

/-- The literal nonlinear scalar forcing after the linear part is removed. -/
@[expose] noncomputable def scalarTailForcing (κ : ℝ) (Ψ A : ℝ → ℝ) (x : ℝ) : ℝ :=
  κ ^ 2 * ((Ψ x - 1) ^ 2 * (Ψ x + 2) + A x ^ 2 * Ψ x)

theorem scalarTailForcing_pos {κ : ℝ} {Ψ A : ℝ → ℝ} (hκ : 0 < κ)
    {x : ℝ} (hΨ : (1 / 2 : ℝ) < Ψ x) (hA : 0 < A x) :
    0 < scalarTailForcing κ Ψ A x := by
  have hΨpos : 0 < Ψ x := by linarith
  have hfactor : 0 ≤ Ψ x + 2 := by linarith
  exact mul_pos (sq_pos_of_pos hκ) (add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) hfactor) (mul_pos (sq_pos_of_pos hA) hΨpos))

/-- The actual aggregate extended forcing behind the four scalar responses. -/
@[expose] noncomputable def scalarExtendedTailForcing {Y : ℝ} (κ : ℝ)
    (α : Ioo (0 : ℝ) 2) (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (t : ℝ) : ℝ :=
  κ ^ 2 * (greenForcing (2 * α) Y ((3 : ℝ) • z.1 ^ 2) t +
    greenForcing (3 * α) Y (z.1 ^ 3) t + greenForcing 2 Y (z.2 ^ 2) t +
    greenForcing (2 + α) Y (z.1 * z.2 ^ 2) t)

private theorem integral_four_combination {K f₁ f₂ f₃ f₄ : ℝ → ℝ} {x C : ℝ}
    (h₁ : IntegrableOn (fun t => K t * f₁ t) (Iic x))
    (h₂ : IntegrableOn (fun t => K t * f₂ t) (Iic x))
    (h₃ : IntegrableOn (fun t => K t * f₃ t) (Iic x))
    (h₄ : IntegrableOn (fun t => K t * f₄ t) (Iic x)) :
    IntegrableOn (fun t => K t * (C * (f₁ t + f₂ t + f₃ t + f₄ t))) (Iic x) ∧
      (∫ t : ℝ in Iic x, K t * (C * (f₁ t + f₂ t + f₃ t + f₄ t))) =
        C * ((∫ t : ℝ in Iic x, K t * f₁ t) +
          (∫ t : ℝ in Iic x, K t * f₂ t) +
          (∫ t : ℝ in Iic x, K t * f₃ t) +
          (∫ t : ℝ in Iic x, K t * f₄ t)) := by
  have he : (fun t => K t * (C * (f₁ t + f₂ t + f₃ t + f₄ t))) =
      (fun t => C * (K t * f₁ t + K t * f₂ t + K t * f₃ t + K t * f₄ t)) := by
    funext t
    ring
  rw [he]
  constructor
  · simpa only [IntegrableOn, Pi.add_apply] using (((h₁.add h₂).add h₃).add h₄).const_mul C
  · have he₁ := integral_add h₁ h₂
    have he₂ := integral_add (h₁.add h₂) h₃
    have he₃ := integral_add ((h₁.add h₂).add h₃) h₄
    simp only [Pi.add_apply] at he₁ he₂ he₃
    rw [integral_const_mul, he₃, he₂, he₁]

/-- The scalar response with coefficient zero is a single genuinely
convergent sinh integral of the aggregate forcing. -/
theorem zeroScalar_sinh_representation {Y : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (x : ℝ) :
    IntegrableOn (fun t => Real.sinh ((α : ℝ) * (x - t)) / α *
      scalarExtendedTailForcing κ α z t) (Iic x) ∧
    scalarReconstruction κ α z 0 x = ∫ t : ℝ in Iic x,
      Real.sinh ((α : ℝ) * (x - t)) / α * scalarExtendedTailForcing κ α z t := by
  have h₁ := integrableOn_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2) x
  have h₂ := integrableOn_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x
  have h₃ := integrableOn_greenResponse α.property.1 α.property.2 (z.2 ^ 2) x
  have h₄ := integrableOn_greenResponse α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x
  have h := integral_four_combination (C := κ ^ 2) h₁ h₂ h₃ h₄
  refine ⟨h.1, ?_⟩
  unfold scalarExtendedTailForcing
  rw [h.2]
  simp only [scalarReconstruction, zero_mul, zero_add, greenResponse]

/-- The scalar velocity with coefficient zero is the convergent cosh
integral of the same actual aggregate forcing. -/
theorem zeroScalar_cosh_representation {Y : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (x : ℝ) :
    IntegrableOn (fun t => Real.cosh ((α : ℝ) * (x - t)) *
      scalarExtendedTailForcing κ α z t) (Iic x) ∧
    scalarReconstructionVelocity κ α z 0 x = ∫ t : ℝ in Iic x,
      Real.cosh ((α : ℝ) * (x - t)) * scalarExtendedTailForcing κ α z t := by
  have h₁ := integrableOn_greenVelocity_integrand α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2) x
  have h₂ := integrableOn_greenVelocity_integrand α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x
  have h₃ := integrableOn_greenVelocity_integrand α.property.1 α.property.2 (z.2 ^ 2) x
  have h₄ := integrableOn_greenVelocity_integrand α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x
  have h := integral_four_combination (C := κ ^ 2) h₁ h₂ h₃ h₄
  refine ⟨h.1, ?_⟩
  unfold scalarExtendedTailForcing
  rw [h.2]
  simp only [scalarReconstructionVelocity, mul_zero, zero_mul, zero_add,
    greenVelocity_eq_integral_cosh]

private theorem exp_double_zeroScalar (r x : ℝ) :
    Real.exp ((2 * r) * x) = Real.exp (r * x) ^ 2 := by
  rw [show (2 * r) * x = r * x + r * x by ring, Real.exp_add, pow_two]

private theorem exp_triple_zeroScalar (r x : ℝ) :
    Real.exp ((3 * r) * x) = Real.exp (r * x) ^ 3 := by
  rw [show (3 * r) * x = r * x + (r * x + r * x) by ring, Real.exp_add, Real.exp_add]
  ring

/-- The aggregate forcing agrees with the actual nonlinear forcing wherever
the normalized input represents the supplied profiles. -/
theorem scalarExtendedTailForcing_eq {κ Y : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (Ψ A : ℝ → ℝ)
    (hz : ∀ x : Iic Y,
      z.1 x = (Ψ (x : ℝ) - 1) / Real.exp ((α : ℝ) * (x : ℝ)) ∧
        z.2 x = A (x : ℝ) / Real.exp (x : ℝ)) (x : Iic Y) :
    scalarExtendedTailForcing κ α z (x : ℝ) = scalarTailForcing κ Ψ A (x : ℝ) := by
  have hraw : Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x = Ψ (x : ℝ) - 1 ∧
      Real.exp (x : ℝ) * z.2 x = A (x : ℝ) := by
    constructor
    · rw [(hz x).1]
      exact mul_div_cancel₀ _ (Real.exp_ne_zero _)
    · rw [(hz x).2]
      exact mul_div_cancel₀ _ (Real.exp_ne_zero _)
  unfold scalarExtendedTailForcing scalarTailForcing
  simp only [greenForcing_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.mul_apply, smul_eq_mul]
  have hΨ : Ψ (x : ℝ) = 1 + Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x := by linarith [hraw.1]
  rw [hΨ, ← hraw.2, exp_double_zeroScalar, exp_triple_zeroScalar]
  have he₂ : Real.exp (2 * (x : ℝ)) = Real.exp (x : ℝ) ^ 2 := by
    simpa only [mul_one, one_mul] using exp_double_zeroScalar 1 (x : ℝ)
  rw [he₂, add_mul, Real.exp_add, he₂]
  ring

private theorem left_integral_pos {f : ℝ → ℝ} {x : ℝ}
    (hint : IntegrableOn f (Iic x)) (hnn : ∀ t ≤ x, 0 ≤ f t)
    (hpos : ∀ t < x, 0 < f t) : 0 < ∫ t : ℝ in Iic x, f t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht; exact hnn t ht) hint).mpr
  have hsubset : Ioo (x - 1) x ⊆ Function.support f ∩ Iic x := by
    intro t ht
    exact ⟨ne_of_gt (hpos t ht.2), ht.2.le⟩
  have hvolume : 0 < volume (Ioo (x - 1) x) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hvolume.trans_le (measure_mono hsubset)

/-- For any actual germ with zero scalar coefficient and positive magnetic
coefficient, the scalar profile and its derivative enter the strict increasing
quadrant sufficiently far left. Bounds, integral convergence, representation,
and integral positivity are all derived inside the proof. -/
theorem zero_scalar_leading_eventually_increasing {κ X G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hκ : 0 < κ) (hG : 0 < G)
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α 0 G Ψ A) :
    ∀ᶠ x : ℝ in atBot, 1 < Ψ x ∧ 0 < deriv Ψ x := by
  let M : ℝ := |G| + 1
  have hM : 0 < M := by dsimp only [M]; linarith [abs_nonneg G]
  have hGM : ‖G‖ < M := by rw [Real.norm_eq_abs]; dsimp only [M]; linarith
  have hf := (tendsto_order.mp hg.scalar_leading.norm).2 M (by simpa only [norm_zero] using hM)
  have ha := (tendsto_order.mp hg.gauge_leading.norm).2 M hGM
  have hψ : ∀ᶠ t : ℝ in atBot, (1 / 2 : ℝ) < Ψ t :=
    hg.psi_left.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hapos : ∀ᶠ t : ℝ in atBot, 0 < A t := by
    filter_upwards [hg.gauge_leading.eventually (eventually_gt_nhds hG)] with t ht
    have hp := mul_pos ht (Real.exp_pos t)
    simpa only [div_mul_cancel₀ _ (Real.exp_ne_zero _)] using hp
  have hdom : ∀ᶠ t : ℝ in atBot, t ≤ X := Iic_mem_atBot X
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (hdom.and (hf.and (ha.and (hψ.and hapos))))
  have hYX : Y ≤ X := (hY Y le_rfl).1
  have hb : ∀ t ≤ Y, ‖(Ψ t - 1) / Real.exp ((α : ℝ) * t)‖ ≤ M :=
    fun t ht => (hY t ht).2.1.le
  have hc : ∀ t ≤ Y, ‖A t / Real.exp ((1 : ℝ) * t)‖ ≤ M := by
    simpa only [one_mul] using fun t ht => (hY t ht).2.2.1.le
  let z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ) :=
    (normalizedProfileBCF (fun t => Ψ t - 1) (hg.psi_regular.continuous.sub continuous_const) hb,
      normalizedProfileBCF A hg.gauge_regular.continuous hc)
  have hz : ∀ t : Iic Y,
      z.1 t = (Ψ (t : ℝ) - 1) / Real.exp ((α : ℝ) * (t : ℝ)) ∧
        z.2 t = A (t : ℝ) / Real.exp (t : ℝ) := by
    intro t
    constructor
    · rfl
    · change A (t : ℝ) / Real.exp ((1 : ℝ) * (t : ℝ)) = _
      rw [one_mul]
  have hr := reconstruction_eq_of_leftGerm α hα hg hYX z hz
  have hforce : ∀ t ≤ Y, 0 < scalarExtendedTailForcing κ α z t := by
    intro t ht
    rw [scalarExtendedTailForcing_eq α z Ψ A hz ⟨t, ht⟩]
    exact scalarTailForcing_pos hκ (hY t ht).2.2.2.1 (hY t ht).2.2.2.2
  filter_upwards [Iio_mem_atBot Y] with x hx
  have hs := zeroScalar_sinh_representation κ α z x
  have hd := zeroScalar_cosh_representation κ α z x
  have hspos : 0 < scalarReconstruction κ α z 0 x := by
    rw [hs.2]
    apply left_integral_pos hs.1
    · intro t ht
      exact mul_nonneg (left_kernel_nonneg α.property.1 ht) (hforce t (ht.trans hx.le)).le
    · intro t ht
      exact mul_pos (div_pos (Real.sinh_pos_iff.mpr
        (mul_pos α.property.1 (sub_pos.mpr ht))) α.property.1) (hforce t (ht.le.trans hx.le))
  have hdpos : 0 < scalarReconstructionVelocity κ α z 0 x := by
    rw [hd.2]
    apply left_integral_pos hd.1
    · intro t ht
      exact mul_nonneg (Real.cosh_pos _).le (hforce t (ht.trans hx.le)).le
    · intro t ht
      exact mul_pos (Real.cosh_pos _) (hforce t (ht.le.trans hx.le))
  have hvalue : Ψ x = 1 + scalarReconstruction κ α z 0 x := hr.1 hx.le
  have hderiv : deriv Ψ x = scalarReconstructionVelocity κ α z 0 x := by
    have he : Ψ =ᶠ[𝓝 x] psiReconstruction κ α z 0 :=
      (eventually_le_nhds hx).mono fun _ ht => hr.1 ht
    exact he.deriv_eq.trans (hasDerivAt_psiReconstruction κ α z 0 x).deriv
  exact ⟨by linarith, hderiv.symm ▸ hdpos⟩

/-- In particular the actual increasing quadrant is reached at a negative
point in the supplied germ's domain. This is a local shooting comparison. -/
theorem zero_scalar_leading_positive_at_left_point {κ X G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hκ : 0 < κ) (hG : 0 < G)
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α 0 G Ψ A) :
    ∃ x ≤ X, x < 0 ∧ 1 < Ψ x ∧ 0 < deriv Ψ x := by
  have hdom : ∀ᶠ t : ℝ in atBot, t ≤ X := Iic_mem_atBot X
  have hneg : ∀ᶠ t : ℝ in atBot, t < 0 := Iio_mem_atBot 0
  obtain ⟨x, hsign, hxX, hxneg⟩ :=
    ((zero_scalar_leading_eventually_increasing α hα hκ hG hg).and
      (hdom.and hneg)).exists
  exact ⟨x, hxX, hxneg, hsign.1, hsign.2⟩

private theorem right_increase_zeroScalar {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∃ b : ℝ, x < b ∧ ∀ y ∈ Ioo x b, f x < f y := by
  have hsl : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y :=
    hf.tendsto_slope.eventually (eventually_gt_nhds hd)
  have hr : ∀ᶠ y in 𝓝[>] x, f x < f y := by
    filter_upwards [nhdsGT_le_nhdsNE x hsl, self_mem_nhdsWithin] with y hsy hy
    exact (slope_pos_iff_of_le hy.le).mp hsy
  obtain ⟨b, hb, hbf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨b, hb, fun y hy => hbf hy⟩

/-- The actual increasing scalar quadrant persists on a finite interval.
A later return would have a compact interior maximum above one, contradicting
the strictly positive scalar acceleration there. No gauge sign is assumed. -/
theorem scalar_increasing_quadrant_on_left_interval {κ a X : ℝ} (hκ : 0 < κ)
    (Ψ A : ℝ → ℝ) (hΨ : ContDiff ℝ 2 Ψ)
    (hode : ∀ t ≤ X, deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2))
    (haX : a ≤ X) (hΨa : 1 < Ψ a) (hda : 0 < deriv Ψ a) :
    ∀ t ∈ Icc a X, 1 < Ψ t ∧ 0 < deriv Ψ t := by
  have hacc {t : ℝ} (ht : t ≤ X) (hΨt : 1 < Ψ t) : 0 < deriv (deriv Ψ) t := by
    rw [hode t ht]
    have hpos : 0 < Ψ t := by linarith
    have hinner : 0 < Ψ t ^ 2 - 1 + A t ^ 2 := by nlinarith [sq_nonneg (A t)]
    exact mul_pos (mul_pos (sq_pos_of_pos hκ) hpos) hinner
  have hΨone : ∀ t ∈ Icc a X, 1 < Ψ t := by
    intro t ht
    by_cases hta : t = a
    · simpa only [hta] using hΨa
    have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
    have hgrow : Ψ a < Ψ t := by
      by_contra hn
      have hreturn : Ψ t ≤ Ψ a := le_of_not_gt hn
      obtain ⟨b, hab, hinc⟩ := right_increase_zeroScalar
        (hΨ.differentiable (by decide) a).hasDerivAt hda
      obtain ⟨y, hay, hym⟩ := exists_between (lt_min hat hab)
      have hyt : y < t := hym.trans_le (min_le_left t b)
      have hyb : y < b := hym.trans_le (min_le_right t b)
      have hΨay : Ψ a < Ψ y := hinc y ⟨hay, hyb⟩
      obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨y, ⟨hay.le, hyt.le⟩⟩ hΨ.continuous.continuousOn
      have hΨyc : Ψ y ≤ Ψ c := hmax ⟨hay.le, hyt.le⟩
      have hac : a < c := by
        by_contra hnc
        have he : c = a := le_antisymm (le_of_not_gt hnc) hc.1
        rw [he] at hΨyc
        exact hΨay.not_ge hΨyc
      have hct : c < t := by
        by_contra hnc
        have he : c = t := le_antisymm hc.2 (le_of_not_gt hnc)
        rw [he] at hΨyc
        linarith
      have hddpos := hacc (hc.2.trans ht.2) (hΨa.trans (hΨay.trans_le hΨyc))
      have hddnonpos := GiantVortex.CHMOGauge.second_deriv_nonpos_of_localMax
        (hmax.isLocalMax (Icc_mem_nhds hac hct)) hΨ.continuous.continuousAt
      exact hddpos.not_ge hddnonpos
    exact hΨa.trans hgrow
  have hvmono : MonotoneOn (deriv Ψ) (Icc a X) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a X)
      hΨ.differentiable_deriv_two.continuous.continuousOn
      hΨ.differentiable_deriv_two.differentiableOn
      (fun t ht => (hacc (interior_subset ht).2 (hΨone t (interior_subset ht))).le)
  intro t ht
  exact ⟨hΨone t ht, hda.trans_le (hvmono ⟨le_rfl, haX⟩ ht ht.1)⟩

/-- The zero-leading scalar branch is already in the strict increasing
quadrant at its actual cutoff. This is a proved local comparison only. -/
theorem zero_scalar_leading_positive_at_cutoff {κ X G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hκ : 0 < κ) (hG : 0 < G)
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α 0 G Ψ A) :
    1 < Ψ X ∧ 0 < deriv Ψ X := by
  obtain ⟨a, haX, _, hΨa, hda⟩ := zero_scalar_leading_positive_at_left_point α hα hκ hG hg
  exact scalar_increasing_quadrant_on_left_interval hκ Ψ A hg.psi_regular
    (fun t ht => (hg.equations t ht).1) haX hΨa hda X ⟨haX, le_rfl⟩

end GiantVortex.CHMO

end
