module

public import GiantVortex.PrivateRawVolterraAffine
public import GiantVortex.WeberActualFirstPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual forcing recovery for raw scalar solutions on a closed left ray

The literal inhomogeneous equation is ξ''=pξ+f and the reference equation is
D''=pD. The actual flux is Dξ'-D'ξ, whose derivative is Df. No division by ξ
or invented perturbation coefficient f/ξ is used.

Both improper integrals are admitted only after their actual L1 hypotheses.
Their zero left traces and within-ray jets are produced here. The existing
terminal-constant argument uses a finite quotient limit with arbitrary A,
including A=0. The final outer L1 condition is an explicit natural analytic
condition on the actual integral, not assumed raw weighted membership.

The only clamp is a local proof extension of a ray-continuous integrand. It
agrees with the original integrand throughout every actual integration ray.
There is no physical-family definition, choice or fallback.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineRawScalarRecoveryV1

/-- The actual inhomogeneous equations give the literal scalar flux jet.
This calculation is valid even at zeros of ξ. -/
theorem forcing_flux_hasDerivWithinAt {c x : ℝ}
    (p f ξ ξp D Dp : ℝ → ℝ)
    (hξ : HasDerivWithinAt ξ (ξp x) (Iic c) x)
    (hξp : HasDerivWithinAt ξp (p x * ξ x + f x) (Iic c) x)
    (hD : HasDerivWithinAt D (Dp x) (Iic c) x)
    (hDp : HasDerivWithinAt Dp (p x * D x) (Iic c) x) :
    HasDerivWithinAt (fun t : ℝ => D t * ξp t - Dp t * ξ t)
      (D x * f x) (Iic c) x := by
  convert (hD.fun_mul hξp).fun_sub (hDp.fun_mul hξ) using 1
  ring

/-- Actual ray L1 gives the genuine cumulative zero trace. Ray continuity
gives its within jet by a local continuous clamp, removed on each whole ray.
The trace proof explicitly uses the supplied L1 improper-integral limit. -/
theorem cumulative_actual_jet_and_zero_limit {c : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic c)) (hc : ContinuousOn g (Iic c)) :
    (∀ x ∈ Iic c, HasDerivWithinAt
      (fun y : ℝ => ∫ t : ℝ in Iic y, g t) (g x) (Iic c) x) ∧
      Tendsto (fun y : ℝ => ∫ t : ℝ in Iic y, g t) atBot (𝓝 0) := by
  let r : ℝ → Iic c := fun t => ⟨min t c, mem_Iic.mpr (min_le_right t c)⟩
  let G : ℝ → ℝ := fun t => g (min t c)
  have hr : Continuous r :=
    (continuous_id.min continuous_const).subtype_mk _
  have hG : Continuous G := by
    apply (hc.domRestrict.comp hr).congr
    intro t
    rfl
  have hiG : IntegrableOn G (Iic c) := by
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [G, min_eq_left ht]
  constructor
  · intro x hx
    have hd := WeberActualModelKernel.cumulative_hasDerivWithinAt hiG hG hx
    have hGx : G x = g x := by simp only [G, min_eq_left hx]
    rw [hGx] at hd
    apply hd.congr_of_mem ?_ hx
    intro y hy
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [G, min_eq_left (ht.trans hy)]
  · have hfinite : Tendsto (fun x : ℝ => ∫ t : ℝ in x..c, g t)
        atBot (𝓝 (∫ t : ℝ in Iic c, g t)) :=
      intervalIntegral_tendsto_integral_Iic c hg tendsto_id
    have hconst : Tendsto (fun _ : ℝ => ∫ t : ℝ in Iic c, g t)
        atBot (𝓝 (∫ t : ℝ in Iic c, g t)) := tendsto_const_nhds
    have hz : Tendsto (fun x : ℝ => (∫ t : ℝ in Iic c, g t) - ∫ t : ℝ in x..c, g t)
        atBot (𝓝 0) := by
      simpa only [sub_self] using hconst.sub hfinite
    apply hz.congr'
    filter_upwards [eventually_le_atBot c] with x hx
    have he := intervalIntegral.integral_Iic_sub_Iic
      (hg.mono_set (Iic_subset_Iic.mpr hx)) hg
    linarith only [he]

/-- Actual forcing L1 produces the first primitive and its zero trace.
The finite quotient limit eliminates the genuine terminal flux constant;
the resulting normalized derivative is a CONCLUSION, not a raw premise. -/
theorem raw_forced_flux_eq_cumulative {c A : ℝ}
    (p f ξ ξp D Dp : ℝ → ℝ)
    (hξ : ∀ x ∈ Iic c, HasDerivWithinAt ξ (ξp x) (Iic c) x)
    (hξp : ∀ x ∈ Iic c, HasDerivWithinAt ξp (p x * ξ x + f x) (Iic c) x)
    (hD : ∀ x ∈ Iic c, HasDerivWithinAt D (Dp x) (Iic c) x)
    (hDp : ∀ x ∈ Iic c, HasDerivWithinAt Dp (p x * D x) (Iic c) x)
    (hDpos : ∀ x ∈ Iic c, 0 < D x)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hquot : Tendsto (fun t : ℝ => ξ t / D t) atBot (𝓝 A))
    (hDf : IntegrableOn (fun t : ℝ => D t * f t) (Iic c))
    (hcDf : ContinuousOn (fun t : ℝ => D t * f t) (Iic c)) :
    (∀ x ∈ Iic c,
      D x * ξp x - Dp x * ξ x = (∫ t : ℝ in Iic x, D t * f t) ∧
      HasDerivWithinAt (fun t : ℝ => ξ t / D t)
        ((D x ^ 2)⁻¹ * ∫ t : ℝ in Iic x, D t * f t) (Iic c) x) ∧
      Tendsto (fun x : ℝ => D x * ξp x - Dp x * ξ x) atBot (𝓝 0) := by
  let J : ℝ → ℝ := fun x => ∫ t : ℝ in Iic x, D t * f t
  have hJ := cumulative_actual_jet_and_zero_limit hDf hcDf
  let H : ℝ → ℝ := fun x => D x * ξp x - Dp x * ξ x - J x
  have hHzero : ∀ x ∈ Iic c, HasDerivWithinAt H 0 (Iic c) x := by
    intro x hx
    simpa only [H, J, Pi.sub_apply, sub_self] using
      (forcing_flux_hasDerivWithinAt p f ξ ξp D Dp
        (hξ x hx) (hξp x hx) (hD x hx) (hDp x hx)).fun_sub (hJ.1 x hx)
  let L0 : ℝ := H c
  have hconstant : ∀ x ∈ Iic c, D x * ξp x - Dp x * ξ x = L0 + J x := by
    intro x hx
    have he := PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic H hHzero hx le_rfl
    change D x * ξp x - Dp x * ξ x - J x = L0 at he
    exact sub_eq_iff_eq_add.mp he
  let V : ℝ → ℝ := fun x => ξ x / D x
  let Vp : ℝ → ℝ := fun x => (ξp x * D x - ξ x * Dp x) / (D x) ^ 2
  have hV : ∀ x ∈ Iic c, HasDerivWithinAt V (Vp x) (Iic c) x := by
    intro x hx
    exact PrivateRawRayQuotient.quotient_hasDerivWithinAt ξ ξp D Dp
      (hξ x hx) (hD x hx) (hDpos x hx).ne'
  have hVflux : ∀ x ∈ Iic c, (D x) ^ 2 * Vp x = L0 + J x := by
    intro x hx
    have hn : (D x) ^ 2 ≠ 0 := pow_ne_zero 2 (hDpos x hx).ne'
    calc
      (D x) ^ 2 * Vp x =
          (ξp x * D x - ξ x * Dp x) * (((D x) ^ 2)⁻¹ * (D x) ^ 2) := by
        dsimp only [Vp]
        ring
      _ = ξp x * D x - ξ x * Dp x := by rw [inv_mul_cancel₀ hn, mul_one]
      _ = D x * ξp x - Dp x * ξ x := by ring
      _ = L0 + J x := hconstant x hx
  have hL0 : L0 = 0 := PrivateVolterraTerminal.terminal_constant_eq_zero
    V Vp D J hV hDpos hDzero hJ.2 hquot hVflux
  have hflux : ∀ x ∈ Iic c, D x * ξp x - Dp x * ξ x = J x := by
    intro x hx
    simpa only [hL0, zero_add] using hconstant x hx
  constructor
  · intro x hx
    refine ⟨hflux x hx, ?_⟩
    have hVp : Vp x = (D x ^ 2)⁻¹ * J x := by
      calc
        Vp x = (D x * ξp x - Dp x * ξ x) / (D x) ^ 2 := by
          dsimp only [Vp]
          ring
        _ = J x / (D x) ^ 2 := by rw [hflux x hx]
        _ = (D x ^ 2)⁻¹ * J x := by ring
    exact (hV x hx).congr_deriv hVp
  · apply hJ.2.congr'
    filter_upwards [eventually_le_atBot c] with x hx
    exact (hflux x hx).symm

/-- The actual absolute outer L1 condition gives its actual cumulative jet
and zero trace, then the checked affine recovery yields the oriented scalar
representation. A may be zero; no weighted membership is a premise. -/
theorem raw_forced_scalar_affine_recovery {c A : ℝ}
    (p f ξ ξp D Dp : ℝ → ℝ)
    (hξ : ∀ x ∈ Iic c, HasDerivWithinAt ξ (ξp x) (Iic c) x)
    (hξp : ∀ x ∈ Iic c, HasDerivWithinAt ξp (p x * ξ x + f x) (Iic c) x)
    (hD : ∀ x ∈ Iic c, HasDerivWithinAt D (Dp x) (Iic c) x)
    (hDp : ∀ x ∈ Iic c, HasDerivWithinAt Dp (p x * D x) (Iic c) x)
    (hDpos : ∀ x ∈ Iic c, 0 < D x)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hquot : Tendsto (fun t : ℝ => ξ t / D t) atBot (𝓝 A))
    (hDf : IntegrableOn (fun t : ℝ => D t * f t) (Iic c))
    (hcDf : ContinuousOn (fun t : ℝ => D t * f t) (Iic c))
    (houter : IntegrableOn (fun s : ℝ => (D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, D t * f t) (Iic c)) :
    (∀ x ∈ Iic c,
      ξ x / D x = A + (∫ s : ℝ in Iic x,
        (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t) ∧
      ξ x = A * D x + D x * (∫ s : ℝ in Iic x,
        (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t)) ∧
      Tendsto (fun x : ℝ => ∫ s : ℝ in Iic x,
        (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t) atBot (𝓝 0) := by
  let J : ℝ → ℝ := fun x => ∫ t : ℝ in Iic x, D t * f t
  let L : ℝ → ℝ := fun x => ∫ s : ℝ in Iic x, (D s ^ 2)⁻¹ * J s
  have hJ := cumulative_actual_jet_and_zero_limit hDf hcDf
  have hraw := raw_forced_flux_eq_cumulative p f ξ ξp D Dp
    hξ hξp hD hDp hDpos hDzero hquot hDf hcDf
  have hcD : ContinuousOn D (Iic c) := fun x hx => (hD x hx).continuousWithinAt
  have hcJ : ContinuousOn J (Iic c) := fun x hx => (hJ.1 x hx).continuousWithinAt
  have hcn : ∀ x ∈ Iic c, D x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hDpos x hx).ne'
  have hcOuter : ContinuousOn (fun s : ℝ => (D s ^ 2)⁻¹ * J s) (Iic c) :=
    ((hcD.pow 2).inv₀ hcn).mul hcJ
  have hL := cumulative_actual_jet_and_zero_limit houter hcOuter
  have hnormFlux : ∀ x ∈ Iic c,
      (D x) ^ 2 * ((D x ^ 2)⁻¹ * J x) = 0 + J x := by
    intro x hx
    rw [← mul_assoc, mul_inv_cancel₀ (hcn x hx), one_mul, zero_add]
  have haffine := PrivateRawVolterraAffine.eq_affine_of_flux
    (b := (0 : ℝ)) (fun x : ℝ => ξ x / D x)
    (fun x : ℝ => (D x ^ 2)⁻¹ * J x) D J L
    (fun x hx => (hraw.1 x hx).2) hDpos hDzero hJ.2 hquot hnormFlux hL.1 hL.2
  refine ⟨?_, hL.2⟩
  intro x hx
  have he : ξ x / D x = A + L x := haffine.2 x hx
  refine ⟨he, ?_⟩
  calc
    ξ x = (ξ x / D x) * D x := (div_mul_cancel₀ (ξ x) (hDpos x hx).ne').symm
    _ = (A + L x) * D x := congrArg (fun z : ℝ => z * D x) he
    _ = A * D x + D x * L x := by ring

end GiantVortex.LeftlineRawScalarRecoveryV1

end
