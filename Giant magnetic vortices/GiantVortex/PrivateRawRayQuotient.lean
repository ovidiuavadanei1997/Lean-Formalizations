module

public import GiantVortex.PrivateVolterraTerminal
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual raw quotients: boundedness follows from their finite limit. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateRawRayQuotient

theorem clamp_tendsto_atBot (c : ℝ) :
    Tendsto (fun t : ℝ => (⟨min t c, min_le_right t c⟩ : Iic c)) atBot
      (comap (fun t : Iic c => (t : ℝ)) atBot) := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atBot.mpr
  intro B
  filter_upwards [eventually_le_atBot B] with t ht
  exact (min_le_left t c).trans ht

theorem bounded_on_Iic_of_finite_limit {c A : ℝ} (v : ℝ → ℝ)
    (hc : Continuous v) (hv : Tendsto v atBot (𝓝 A)) :
    ∃ M : ℝ, ∀ x ≤ c, ‖v x‖ ≤ M := by
  let F : ℝ → ℝ := fun x => v (min x c)
  have hF : Continuous F := hc.comp (continuous_id.min continuous_const)
  have hbot : Tendsto F atBot (𝓝 A) := by
    apply hv.congr'
    filter_upwards [eventually_le_atBot c] with x hx
    simp only [F, min_eq_left hx]
  have htop : Tendsto F atTop (𝓝 (v c)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop c] with x hx
    simp only [F, min_eq_right hx]
  have hb : Bornology.IsBounded (range F) :=
    hF.isBounded_range_iff_isBigO_atTop_atBot.mpr
      ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨M, fun x hx => ?_⟩
  simpa only [F, min_eq_left hx] using hM (F x) ⟨x, rfl⟩

theorem exists_bcf_of_finite_limit {c A : ℝ} (v : C(Iic c, ℝ))
    (hv : Tendsto v (comap (fun t : Iic c => (t : ℝ)) atBot) (𝓝 A)) :
    ∃ f : Iic c →ᵇ ℝ, ∀ x, f x = v x := by
  let V : ℝ → ℝ := fun t => v ⟨min t c, min_le_right t c⟩
  have hV : Continuous V :=
    v.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)
  have hVl : Tendsto V atBot (𝓝 A) := hv.comp (clamp_tendsto_atBot c)
  obtain ⟨M, hM⟩ := bounded_on_Iic_of_finite_limit V hV hVl
  have hb : ∀ x : Iic c, ‖v x‖ ≤ M := by
    intro x
    simpa only [V, min_eq_left x.property] using hM x x.property
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup v v.continuous M hb,
    fun _ => rfl⟩

theorem quotient_hasDerivWithinAt {c x : ℝ}
    (u up D Dp : ℝ → ℝ)
    (hu : HasDerivWithinAt u (up x) (Iic c) x)
    (hD : HasDerivWithinAt D (Dp x) (Iic c) x)
    (hn : D x ≠ 0) :
    HasDerivWithinAt (fun t => u t / D t)
      ((up x * D x - u x * Dp x) / (D x) ^ 2) (Iic c) x := by
  exact hu.div hD hn

theorem quotient_flux_hasDerivWithinAt {c x : ℝ}
    (p q u up D Dp : ℝ → ℝ)
    (hu : HasDerivWithinAt u (up x) (Iic c) x)
    (hup : HasDerivWithinAt up ((p x + q x) * u x) (Iic c) x)
    (hD : HasDerivWithinAt D (Dp x) (Iic c) x)
    (hDp : HasDerivWithinAt Dp (p x * D x) (Iic c) x) :
    HasDerivWithinAt (fun t => D t * up t - Dp t * u t)
      (q x * D x * u x) (Iic c) x := by
  convert (hD.fun_mul hup).fun_sub (hDp.fun_mul hu) using 1; ring

theorem exists_terminal_constant {c : ℝ}
    (p q u up D Dp J : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c,
      HasDerivWithinAt up ((p x + q x) * u x) (Iic c) x)
    (hD : ∀ x ∈ Iic c, HasDerivWithinAt D (Dp x) (Iic c) x)
    (hDp : ∀ x ∈ Iic c,
      HasDerivWithinAt Dp (p x * D x) (Iic c) x)
    (hJ : ∀ x ∈ Iic c,
      HasDerivWithinAt J (q x * D x * u x) (Iic c) x) :
    ∃ b : ℝ, ∀ x ∈ Iic c, D x * up x - Dp x * u x = b + J x := by
  let F : ℝ → ℝ := fun x => D x * up x - Dp x * u x - J x
  have hd : ∀ x ∈ Iic c, HasDerivWithinAt F 0 (Iic c) x := by
    intro x hx
    simpa only [F, Pi.sub_apply, sub_self] using
      (quotient_flux_hasDerivWithinAt p q u up D Dp
        (hu x hx) (hup x hx) (hD x hx) (hDp x hx)).fun_sub (hJ x hx)
  refine ⟨F c, fun x hx => ?_⟩
  have he := PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic F hd hx le_rfl
  change D x * up x - Dp x * u x - J x = F c at he
  exact sub_eq_iff_eq_add.mp he

end GiantVortex.PrivateRawRayQuotient

end
