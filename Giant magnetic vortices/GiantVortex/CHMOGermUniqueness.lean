module

public import GiantVortex.CHMOLeftGerm
public import GiantVortex.CHMOIVP
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characterization and uniqueness of actual CHMO left germs

The linear argument first proves uniqueness from genuine left value and
derivative limits. It is then used to derive, rather than assume, the
Volterra representation of any supplied classical left germ.
-/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace GiantVortex.CHMO

private theorem exp_pair_germ (r x : ℝ) :
    Real.exp (-r * x) * Real.exp (r * x) = 1 := by
  rw [← Real.exp_add]
  have he : -r * x + r * x = 0 := by ring
  rw [he, Real.exp_zero]

private theorem tendsto_exp_rate_germ {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.exp (r * x)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos hr).2 tendsto_id)

/-- A derivative which actually vanishes on the closed left half-line makes
the function constant there, by the convex mean-value estimate. -/
theorem eqOn_Iic_of_hasDerivAt_zero {f : ℝ → ℝ} {X : ℝ}
    (hf : ∀ x ≤ X, HasDerivAt f 0 x) {x y : ℝ} (hx : x ≤ X) (hy : y ≤ X) :
    f x = f y := by
  have hn : ‖f y - f x‖ ≤ (0 : ℝ) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt)
      (fun _ _ => by simp) (convex_Iic X) hx hy
  have hz : f y - f x = 0 := norm_eq_zero.mp
    (le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _))
  exact (sub_eq_zero.mp hz).symm

private theorem zeroOn_Iic_of_hasDerivAt_zero_of_tendsto {f : ℝ → ℝ} {X : ℝ}
    (hf : ∀ x ≤ X, HasDerivAt f 0 x) (hlim : Tendsto f atBot (𝓝 0)) :
    ∀ x ≤ X, f x = 0 := by
  have hc : Tendsto f atBot (𝓝 (f X)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Iic_mem_atBot X] with x hx
    exact (eqOn_Iic_of_hasDerivAt_zero hf hx le_rfl).symm
  have hz : f X = 0 := tendsto_nhds_unique hc hlim
  intro x hx
  exact (eqOn_Iic_of_hasDerivAt_zero hf hx le_rfl).trans hz

/-- The two genuine normalized left limits exclude every homogeneous
solution. No Volterra representation or uniqueness premise is assumed. -/
theorem homogeneous_left_eq_zero {q X : ℝ} (hq : 0 < q) (u : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hode : ∀ x ≤ X, deriv (deriv u) x = q ^ 2 * u x)
    (hv : Tendsto (fun x => Real.exp (-q * x) * u x) atBot (𝓝 0))
    (hd : Tendsto (fun x => Real.exp (-q * x) * deriv u x) atBot (𝓝 0)) :
    ∀ x ≤ X, u x = 0 := by
  let w : ℝ → ℝ := fun x => Real.exp (-q * x) * (deriv u x + q * u x)
  have hw : ∀ x ≤ X, HasDerivAt w 0 x := by
    intro x hx
    have he : HasDerivAt (fun y : ℝ => Real.exp (-q * y)) (Real.exp (-q * x) * -q) x := by
      simpa using ((hasDerivAt_id x).const_mul (-q)).exp
    have h₀ := (hu.differentiable (by decide) x).hasDerivAt
    have h₁ := (hu.differentiable_deriv_two x).hasDerivAt
    convert he.mul (h₁.add (h₀.const_mul q)) using 1
    rw [hode x hx]
    simp only [Pi.add_apply]
    ring
  have hwlim : Tendsto w atBot (𝓝 0) := by
    convert hd.add (hv.const_mul q) using 1
    · funext x
      dsimp only [w]
      ring
    · simp
  have hwzero := zeroOn_Iic_of_hasDerivAt_zero_of_tendsto hw hwlim
  let v : ℝ → ℝ := fun x => Real.exp (q * x) * u x
  have hvd : ∀ x ≤ X, HasDerivAt v 0 x := by
    intro x hx
    have he : HasDerivAt (fun y : ℝ => Real.exp (q * y)) (Real.exp (q * x) * q) x := by
      simpa using ((hasDerivAt_id x).const_mul q).exp
    have h₀ := (hu.differentiable (by decide) x).hasDerivAt
    have hz : deriv u x + q * u x = 0 := by
      have hwx := hwzero x hx
      change Real.exp (-q * x) * (deriv u x + q * u x) = 0 at hwx
      exact (mul_eq_zero.mp hwx).resolve_left (Real.exp_ne_zero _)
    convert he.mul h₀ using 1
    linear_combination -(Real.exp (q * x)) * hz
  have hvlim : Tendsto v atBot (𝓝 0) := by
    have ht := (tendsto_exp_rate_germ (by linarith : 0 < 2 * q)).mul hv
    simp only [zero_mul] at ht
    convert ht using 1
    funext x
    dsimp only [v]
    have he : Real.exp ((2 * q) * x) * Real.exp (-q * x) = Real.exp (q * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc, he]
  have hvzero := zeroOn_Iic_of_hasDerivAt_zero_of_tendsto hvd hvlim
  intro x hx
  have hz := hvzero x hx
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

/-- Two classical responses with equal forced equations and the same actual
left value/derivative coefficients agree throughout the half-line. -/
theorem linear_left_unique {q X L D : ℝ} (hq : 0 < q) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hode : ∀ x ≤ X,
      deriv (deriv u) x - q ^ 2 * u x = deriv (deriv v) x - q ^ 2 * v x)
    (huv : Tendsto (fun x => u x / Real.exp (q * x)) atBot (𝓝 L))
    (hvv : Tendsto (fun x => v x / Real.exp (q * x)) atBot (𝓝 L))
    (hud : Tendsto (fun x => deriv u x / Real.exp (q * x)) atBot (𝓝 D))
    (hvd : Tendsto (fun x => deriv v x / Real.exp (q * x)) atBot (𝓝 D)) :
    ∀ x ≤ X, u x = v x := by
  let w : ℝ → ℝ := fun x => u x - v x
  have hdw : deriv w = fun x => deriv u x - deriv v x :=
    funext fun x => (((hu.differentiable (by decide) x).hasDerivAt).sub
      ((hv.differentiable (by decide) x).hasDerivAt)).deriv
  have hwode : ∀ x ≤ X, deriv (deriv w) x = q ^ 2 * w x := by
    intro x hx
    rw [hdw]
    change deriv (deriv u - deriv v) x = _
    rw [((hu.differentiable_deriv_two x).hasDerivAt.sub
      (hv.differentiable_deriv_two x).hasDerivAt).deriv]
    dsimp only [w]
    linarith [hode x hx]
  have hwv : Tendsto (fun x => Real.exp (-q * x) * w x) atBot (𝓝 0) := by
    have ht := huv.sub hvv
    simp only [sub_self] at ht
    convert ht using 1
    funext x
    dsimp only [w]
    rw [neg_mul, Real.exp_neg]
    ring
  have hwd : Tendsto (fun x => Real.exp (-q * x) * deriv w x) atBot (𝓝 0) := by
    have ht := hud.sub hvd
    simp only [sub_self] at ht
    rw [hdw]
    convert ht using 1
    funext x
    rw [neg_mul, Real.exp_neg]
    ring
  intro x hx
  exact sub_eq_zero.mp (homogeneous_left_eq_zero hq w (hu.sub hv) hwode hwv hwd x hx)

/-- Continuous normalized data on an actual half-line become a bounded
continuous function only after their genuine pointwise bound is supplied. -/
@[expose] noncomputable def normalizedProfileBCF {q Y M : ℝ} (u : ℝ → ℝ)
    (hu : Continuous u) (hb : ∀ x ≤ Y, ‖u x / Real.exp (q * x)‖ ≤ M) : Iic Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => u (x : ℝ) / Real.exp (q * (x : ℝ)))
    ((hu.comp continuous_subtype_val).div
      (by fun_prop : Continuous (fun x : Iic Y => Real.exp (q * (x : ℝ))))
      (fun _ => Real.exp_ne_zero _))
    M (fun x => hb x x.property)

theorem normalizedProfileBCF_apply {q Y M : ℝ} (u : ℝ → ℝ) (hu : Continuous u)
    (hb : ∀ x ≤ Y, ‖u x / Real.exp (q * x)‖ ≤ M) (x : Iic Y) :
    normalizedProfileBCF u hu hb x = u (x : ℝ) / Real.exp (q * (x : ℝ)) := rfl

theorem norm_normalizedProfileBCF_le {q Y M : ℝ} (u : ℝ → ℝ) (hu : Continuous u)
    (hM : 0 ≤ M) (hb : ∀ x ≤ Y, ‖u x / Real.exp (q * x)‖ ≤ M) :
    ‖normalizedProfileBCF u hu hb‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr fun x => hb x x.property

private theorem exp_double_germ (r x : ℝ) : Real.exp ((2 * r) * x) = Real.exp (r * x) ^ 2 := by
  rw [show (2 * r) * x = r * x + r * x by ring, Real.exp_add, pow_two]

private theorem exp_triple_germ (r x : ℝ) : Real.exp ((3 * r) * x) = Real.exp (r * x) ^ 3 := by
  rw [show (3 * r) * x = r * x + (r * x + r * x) by ring, Real.exp_add, Real.exp_add]
  ring

private theorem scalarReconstruction_linear_ode {Y : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (F x : ℝ) :
    deriv (deriv (scalarReconstruction κ α z F)) x -
        (α : ℝ) ^ 2 * scalarReconstruction κ α z F x = κ ^ 2 *
      (greenForcing (2 * α) Y ((3 : ℝ) • z.1 ^ 2) x +
        greenForcing (3 * α) Y (z.1 ^ 3) x + greenForcing 2 Y (z.2 ^ 2) x +
        greenForcing (2 + α) Y (z.1 * z.2 ^ 2) x) := by
  have hd : deriv (scalarReconstruction κ α z F) = scalarReconstructionVelocity κ α z F :=
    funext fun t => (hasDerivAt_scalarReconstruction κ α z F t).deriv
  rw [hd, (hasDerivAt_scalarReconstructionVelocity κ α z F x).deriv]
  ring

private theorem gaugeReconstruction_linear_ode {Y : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ)) (G x : ℝ) :
    deriv (deriv (gaugeReconstruction α z G)) x - gaugeReconstruction α z G x =
      greenForcing (1 + α) Y ((2 : ℝ) • (z.1 * z.2)) x +
        greenForcing (1 + 2 * α) Y (z.1 ^ 2 * z.2) x := by
  have hd : deriv (gaugeReconstruction α z G) = gaugeReconstructionVelocity α z G :=
    funext fun t => (hasDerivAt_gaugeReconstruction α z G t).deriv
  rw [hd, (hasDerivAt_gaugeReconstructionVelocity α z G x).deriv]
  ring

/-- Any actual classical germ agrees with the Green reconstruction of its
own bounded normalized inputs. This derives the representation from its
equations and the prescribed limits. -/
theorem reconstruction_eq_of_leftGerm {κ X Y F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A) (hY : Y ≤ X)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ))
    (hz : ∀ x : Iic Y,
      z.1 x = (Ψ (x : ℝ) - 1) / Real.exp ((α : ℝ) * (x : ℝ)) ∧
        z.2 x = A (x : ℝ) / Real.exp (x : ℝ)) :
    EqOn Ψ (psiReconstruction κ α z F) (Iic Y) ∧
      EqOn A (gaugeReconstruction α z G) (Iic Y) := by
  have hraw (x : Iic Y) :
      Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x = Ψ (x : ℝ) - 1 ∧
        Real.exp (x : ℝ) * z.2 x = A (x : ℝ) := by
    constructor
    · rw [(hz x).1]
      exact mul_div_cancel₀ _ (Real.exp_ne_zero _)
    · rw [(hz x).2]
      exact mul_div_cancel₀ _ (Real.exp_ne_zero _)
  have hscalar : ∀ x ≤ Y, Ψ x - 1 = scalarReconstruction κ α z F x := by
    apply linear_left_unique α.property.1 (fun x => Ψ x - 1) (scalarReconstruction κ α z F)
      (hg.psi_regular.sub contDiff_const) (contDiff_two_scalarReconstruction κ α z F)
    · intro t ht
      let x : Iic Y := ⟨t, ht⟩
      rw [deriv_sub_const_fun]
      rw [(hg.equations t (ht.trans hY)).1, scalarReconstruction_linear_ode]
      change κ ^ 2 * Ψ (x : ℝ) * (Ψ (x : ℝ) ^ 2 - 1 + A (x : ℝ) ^ 2) -
          (α : ℝ) ^ 2 * (Ψ (x : ℝ) - 1) = _
      have hext (h : Iic Y →ᵇ ℝ) : extendLeft Y h t = h x :=
        extendLeft_apply_of_le Y h t ht
      simp only [greenForcing, hext, BoundedContinuousFunction.smul_apply,
        BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.mul_apply, smul_eq_mul]
      have hΨ : Ψ (x : ℝ) = 1 + Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x := by
        linarith [(hraw x).1]
      rw [hΨ, ← (hraw x).2, hα, exp_double_germ, exp_triple_germ]
      have he₂ : Real.exp (2 * (x : ℝ)) = Real.exp (x : ℝ) ^ 2 := by
        simpa only [mul_one, one_mul] using exp_double_germ 1 (x : ℝ)
      rw [he₂, add_mul, Real.exp_add, he₂]
      ring
    · exact hg.scalar_leading
    · exact tendsto_normalized_scalarReconstruction κ α z F
    · simpa only [deriv_sub_const] using hg.scalar_derivative_leading
    · exact tendsto_normalized_scalarReconstruction_deriv κ α z F
  have hgauge : ∀ x ≤ Y, A x = gaugeReconstruction α z G x := by
    apply linear_left_unique (by norm_num : (0 : ℝ) < 1) A (gaugeReconstruction α z G)
      hg.gauge_regular (contDiff_two_gaugeReconstruction α z G)
    · intro t ht
      let x : Iic Y := ⟨t, ht⟩
      simp only [one_pow, one_mul]
      rw [(hg.equations t (ht.trans hY)).2, gaugeReconstruction_linear_ode]
      change Ψ (x : ℝ) ^ 2 * A (x : ℝ) - A (x : ℝ) = _
      have hext (h : Iic Y →ᵇ ℝ) : extendLeft Y h t = h x :=
        extendLeft_apply_of_le Y h t ht
      simp only [greenForcing, hext, BoundedContinuousFunction.smul_apply,
        BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.mul_apply, smul_eq_mul]
      have hΨ : Ψ (x : ℝ) = 1 + Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x := by
        linarith [(hraw x).1]
      rw [hΨ, ← (hraw x).2]
      simp only [add_mul, Real.exp_add, one_mul, exp_double_germ]
      ring
    · simpa only [one_mul] using hg.gauge_leading
    · simpa only [one_mul] using tendsto_normalized_gaugeReconstruction α z G
    · simpa only [one_mul] using hg.gauge_derivative_leading
    · simpa only [one_mul] using tendsto_normalized_gaugeReconstruction_deriv α z G
  refine ⟨?_, hgauge⟩
  intro x hx
  change Ψ x = 1 + scalarReconstruction κ α z F x
  linarith [hscalar x hx]

/-- Consequently any bounded normalized input of an actual classical germ
is a genuine fixed point of the literal nonlinear Volterra map. -/
theorem fixedPoint_of_leftGerm {κ X Y F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A) (hY : Y ≤ X)
    (z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ))
    (hz : ∀ x : Iic Y,
      z.1 x = (Ψ (x : ℝ) - 1) / Real.exp ((α : ℝ) * (x : ℝ)) ∧
        z.2 x = A (x : ℝ) / Real.exp (x : ℝ)) :
    z = (BoundedContinuousFunction.const (Iic Y) F,
      BoundedContinuousFunction.const (Iic Y) G) + nonlinearCorrection κ Y α z := by
  have hr := reconstruction_eq_of_leftGerm α hα hg hY z hz
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    change z.1 x = F + κ ^ 2 * (_ + _ + _ + _)
    simp only [weightedGreen_eq_normalized_greenResponse]
    rw [(hz x).1, hr.1 x.property]
    change (1 + scalarReconstruction κ α z F (x : ℝ) - 1) /
      Real.exp ((α : ℝ) * (x : ℝ)) = _
    rw [add_sub_cancel_left]
    unfold scalarReconstruction
    rw [neg_mul, Real.exp_neg]
    field_simp

  · apply BoundedContinuousFunction.ext
    intro x
    change z.2 x = G + (_ + _)
    simp only [weightedGreen_eq_normalized_greenResponse, neg_one_mul]
    rw [(hz x).2, hr.2 x.property]
    unfold gaugeReconstruction
    rw [Real.exp_neg]
    field_simp

private theorem exists_Iic_norm_bound_of_tendsto {f : ℝ → ℝ} {L M : ℝ}
    (hf : Tendsto f atBot (𝓝 L)) (hM : ‖L‖ < M) :
    ∃ Y : ℝ, ∀ x ≤ Y, ‖f x‖ ≤ M := by
  have he := (tendsto_order.mp hf.norm).2 M hM
  obtain ⟨Y, hY⟩ := eventually_atBot.mp he
  exact ⟨Y, fun x hx => (hY x hx).le⟩

/-- Any two actual classical left germs with the same leading coefficients
agree on a common left half-line. All normalized bounds and the common
contraction cutoff are obtained from the actual limits. -/
theorem leftGerms_eq_on_common_tail {κ X₁ X₂ F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ}
    (h₁ : IsLeftGerm κ X₁ α F G Ψ₁ A₁) (h₂ : IsLeftGerm κ X₂ α F G Ψ₂ A₂) :
    ∃ Y ≤ min X₁ X₂, EqOn Ψ₁ Ψ₂ (Iic Y) ∧ EqOn A₁ A₂ (Iic Y) := by
  let M : ℝ := 2 * (|F| + |G| + 1)
  have hM : 0 < M := by dsimp only [M]; linarith [abs_nonneg F, abs_nonneg G]
  have hFM : ‖F‖ < M := by rw [Real.norm_eq_abs]; dsimp only [M]; linarith [abs_nonneg F, abs_nonneg G]
  have hGM : ‖G‖ < M := by rw [Real.norm_eq_abs]; dsimp only [M]; linarith [abs_nonneg F, abs_nonneg G]
  obtain ⟨Yf₁, hf₁⟩ := exists_Iic_norm_bound_of_tendsto h₁.scalar_leading hFM
  obtain ⟨Yg₁, hg₁⟩ := exists_Iic_norm_bound_of_tendsto h₁.gauge_leading hGM
  obtain ⟨Yf₂, hf₂⟩ := exists_Iic_norm_bound_of_tendsto h₂.scalar_leading hFM
  obtain ⟨Yg₂, hg₂⟩ := exists_Iic_norm_bound_of_tendsto h₂.gauge_leading hGM
  have hp := (tendsto_order.mp (scalarContractionBound_tendsto_zero κ M α)).2
    (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have ha := (tendsto_order.mp (gaugeContractionBound_tendsto_zero M α)).2
    (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hp.and ha)
  let Y : ℝ := min X₁ (min X₂ (min Yf₁ (min Yg₁ (min Yf₂ (min Yg₂ T)))))
  have hYX₁ : Y ≤ X₁ := by simp [Y, min_le_iff]
  have hYX₂ : Y ≤ X₂ := by simp [Y, min_le_iff]
  have hYf₁ : Y ≤ Yf₁ := by simp [Y, min_le_iff]
  have hYg₁ : Y ≤ Yg₁ := by simp [Y, min_le_iff]
  have hYf₂ : Y ≤ Yf₂ := by simp [Y, min_le_iff]
  have hYg₂ : Y ≤ Yg₂ := by simp [Y, min_le_iff]
  have hYT : Y ≤ T := by simp [Y, min_le_iff]
  have hb₁ : ∀ x ≤ Y, ‖(Ψ₁ x - 1) / Real.exp ((α : ℝ) * x)‖ ≤ M :=
    fun x hx => hf₁ x (hx.trans hYf₁)
  have hc₁ : ∀ x ≤ Y, ‖A₁ x / Real.exp ((1 : ℝ) * x)‖ ≤ M := by
    simpa only [one_mul] using fun x hx => hg₁ x (hx.trans hYg₁)
  have hb₂ : ∀ x ≤ Y, ‖(Ψ₂ x - 1) / Real.exp ((α : ℝ) * x)‖ ≤ M :=
    fun x hx => hf₂ x (hx.trans hYf₂)
  have hc₂ : ∀ x ≤ Y, ‖A₂ x / Real.exp ((1 : ℝ) * x)‖ ≤ M := by
    simpa only [one_mul] using fun x hx => hg₂ x (hx.trans hYg₂)
  let z : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ) :=
    (normalizedProfileBCF (fun x => Ψ₁ x - 1) (h₁.psi_regular.continuous.sub continuous_const) hb₁,
      normalizedProfileBCF A₁ h₁.gauge_regular.continuous hc₁)
  let w : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ) :=
    (normalizedProfileBCF (fun x => Ψ₂ x - 1) (h₂.psi_regular.continuous.sub continuous_const) hb₂,
      normalizedProfileBCF A₂ h₂.gauge_regular.continuous hc₂)
  have hz : ∀ x : Iic Y,
      z.1 x = (Ψ₁ (x : ℝ) - 1) / Real.exp ((α : ℝ) * (x : ℝ)) ∧
        z.2 x = A₁ (x : ℝ) / Real.exp (x : ℝ) := by
    intro x
    constructor
    · rfl
    · change A₁ (x : ℝ) / Real.exp ((1 : ℝ) * (x : ℝ)) = _
      rw [one_mul]
  have hw : ∀ x : Iic Y,
      w.1 x = (Ψ₂ (x : ℝ) - 1) / Real.exp ((α : ℝ) * (x : ℝ)) ∧
        w.2 x = A₂ (x : ℝ) / Real.exp (x : ℝ) := by
    intro x
    constructor
    · rfl
    · change A₂ (x : ℝ) / Real.exp ((1 : ℝ) * (x : ℝ)) = _
      rw [one_mul]
  have hzn : ‖z‖ ≤ M := by
    rw [Prod.norm_def]
    exact max_le (norm_normalizedProfileBCF_le _
      (h₁.psi_regular.continuous.sub continuous_const) hM.le hb₁)
      (norm_normalizedProfileBCF_le _ h₁.gauge_regular.continuous hM.le hc₁)
  have hwn : ‖w‖ ≤ M := by
    rw [Prod.norm_def]
    exact max_le (norm_normalizedProfileBCF_le _
      (h₂.psi_regular.continuous.sub continuous_const) hM.le hb₂)
      (norm_normalizedProfileBCF_le _ h₂.gauge_regular.continuous hM.le hc₂)
  have hzfix := fixedPoint_of_leftGerm α hα h₁ hYX₁ z hz
  have hwfix := fixedPoint_of_leftGerm α hα h₂ hYX₂ w hw
  have hdiff := normalized_fixedPoint_parameter_difference_le α
    (hT Y hYT).1.le (hT Y hYT).2.le hzn hwn hzfix hwfix
  simp only [sub_self, abs_zero, max_self, mul_zero] at hdiff
  have hzw : z = w := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm hdiff (norm_nonneg _)))
  refine ⟨Y, le_min hYX₁ hYX₂, ?_, ?_⟩
  · intro x hx
    have he := congrArg (fun u : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ) => u.1 ⟨x, hx⟩) hzw
    rw [(hz ⟨x, hx⟩).1, (hw ⟨x, hx⟩).1] at he
    have he' := congrArg (fun v => Real.exp ((α : ℝ) * x) * v) he
    simp only [mul_div_cancel₀ _ (Real.exp_ne_zero _)] at he'
    linarith
  · intro x hx
    have he := congrArg (fun u : (Iic Y →ᵇ ℝ) × (Iic Y →ᵇ ℝ) => u.2 ⟨x, hx⟩) hzw
    rw [(hz ⟨x, hx⟩).2, (hw ⟨x, hx⟩).2] at he
    have he' := congrArg (fun v => Real.exp x * v) he
    simpa only [mul_div_cancel₀ _ (Real.exp_ne_zero _)] using he'

/-- A supplied left germ gives the actual CHMO Cauchy-state derivative at
each point where its nonlinear equations hold. -/
theorem state_hasDerivAt_of_leftGerm {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A) {t : ℝ} (ht : t ≤ X) :
    HasDerivAt (GiantVortex.CHMOIVP.state Ψ A)
      (GiantVortex.CHMOIVP.vectorField κ (GiantVortex.CHMOIVP.state Ψ A t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt Ψ (deriv Ψ t) t
    exact (hg.psi_regular.differentiable (by decide) t).hasDerivAt
  · change HasDerivAt (deriv Ψ) (κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2)) t
    rw [← (hg.equations t ht).1]
    exact (hg.psi_regular.differentiable_deriv_two t).hasDerivAt
  · change HasDerivAt A (deriv A t) t
    exact (hg.gauge_regular.differentiable (by decide) t).hasDerivAt
  · change HasDerivAt (deriv A) (Ψ t ^ 2 * A t) t
    rw [← (hg.equations t ht).2]
    exact (hg.gauge_regular.differentiable_deriv_two t).hasDerivAt

/-- True germ uniqueness propagates over the complete common half-line by
the checked local IVP theorem; continuity includes its boundary point. -/
theorem leftGerms_eqOn_overlap {κ X₁ X₂ F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ}
    (h₁ : IsLeftGerm κ X₁ α F G Ψ₁ A₁) (h₂ : IsLeftGerm κ X₂ α F G Ψ₂ A₂) :
    EqOn Ψ₁ Ψ₂ (Iic (min X₁ X₂)) ∧ EqOn A₁ A₂ (Iic (min X₁ X₂)) := by
  obtain ⟨Y, hY, hΨ, hA⟩ := leftGerms_eq_on_common_tail α hα h₁ h₂
  let B : ℝ := min X₁ X₂
  let t₀ : ℝ := Y - 1
  have ht₀Y : t₀ < Y := by dsimp only [t₀]; linarith
  have ht₀B : t₀ < B := lt_of_lt_of_le ht₀Y hY
  have hΨnhds : Ψ₁ =ᶠ[𝓝 t₀] Ψ₂ :=
    (eventually_le_nhds ht₀Y).mono fun t ht => hΨ ht
  have hAnhds : A₁ =ᶠ[𝓝 t₀] A₂ :=
    (eventually_le_nhds ht₀Y).mono fun t ht => hA ht
  have hstate : GiantVortex.CHMOIVP.state Ψ₁ A₁ t₀ =
      GiantVortex.CHMOIVP.state Ψ₂ A₂ t₀ := by
    funext i
    fin_cases i
    · exact hΨ ht₀Y.le
    · exact hΨnhds.deriv_eq
    · exact hA ht₀Y.le
    · exact hAnhds.deriv_eq
  have hstates : EqOn (GiantVortex.CHMOIVP.state Ψ₁ A₁)
      (GiantVortex.CHMOIVP.state Ψ₂ A₂) (Iio B) := by
    intro x hx
    let a : ℝ := min t₀ x - 1
    let b : ℝ := (max t₀ x + B) / 2
    have hm : max t₀ x < B := max_lt ht₀B hx
    have hat₀ : a < t₀ := by dsimp only [a]; linarith [min_le_left t₀ x]
    have hax : a < x := by dsimp only [a]; linarith [min_le_right t₀ x]
    have ht₀b : t₀ < b := by dsimp only [b]; linarith [le_max_left t₀ x]
    have hxb : x < b := by dsimp only [b]; linarith [le_max_right t₀ x]
    have hbB : b ≤ B := by dsimp only [b]; linarith
    have heq := GiantVortex.CHMOIVP.state_curve_unique_on_Ioo κ a b t₀
      (GiantVortex.CHMOIVP.state Ψ₁ A₁) (GiantVortex.CHMOIVP.state Ψ₂ A₂)
      ⟨hat₀, ht₀b⟩
      (fun t ht => state_hasDerivAt_of_leftGerm h₁
        (ht.2.le.trans (hbB.trans (min_le_left X₁ X₂))))
      (fun t ht => state_hasDerivAt_of_leftGerm h₂
        (ht.2.le.trans (hbB.trans (min_le_right X₁ X₂)))) hstate
    exact heq ⟨hax, hxb⟩
  have hψopen : EqOn Ψ₁ Ψ₂ (Iio B) := by
    intro x hx
    exact congrArg (fun z : Fin 4 → ℝ => z 0) (hstates hx)
  have haopen : EqOn A₁ A₂ (Iio B) := by
    intro x hx
    exact congrArg (fun z : Fin 4 → ℝ => z 2) (hstates hx)
  exact ⟨by simpa only [closure_Iio] using
      hψopen.closure h₁.psi_regular.continuous h₂.psi_regular.continuous,
    by simpa only [closure_Iio] using
      haopen.closure h₁.gauge_regular.continuous h₂.gauge_regular.continuous⟩

end GiantVortex.CHMO

end
