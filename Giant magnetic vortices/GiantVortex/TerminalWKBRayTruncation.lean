module

public import GiantVortex.TerminalWKBRayKernels
public import GiantVortex.FiniteWeberVolterraSlopeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact right-ray truncation identities and weighted bounds for the
value and derivative kernels. The action base stays fixed at L. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

@[expose] noncomputable def rayValue (p E f : ℝ → ℝ) (L x : ℝ) : ℝ :=
  ∫ s in Ici x, terminalKernel p L x s * E s * f s

@[expose] noncomputable def raySlope (p E f : ℝ → ℝ) (L x : ℝ) : ℝ :=
  -(2 * p x) * ∫ s in Ici x, terminalSlopeKernel p L x s * E s * f s

theorem rayValue_sub_truncation {p E f : ℝ → ℝ} {L M x F : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hf : Continuous f) (hi : IntegrableOn (fun s => |E s| / p s) (Ici L))
    (hbound : ∀ s ∈ Ici L, |f s| ≤ F) (hx : x ∈ Icc L M) :
    rayValue p E f L x - terminalValue p E f L M x =
      ∫ s in Ici M, terminalKernel p L x s * E s * f s := by
  have hi' := (integrableOn_terminalKernels hp hp0 hE hf
    (hi.mono_set (Ici_subset_Ici.mpr hx.1))
    (fun s hs => hbound s (hx.1.trans hs)) L x le_rfl).1
  have he := intervalIntegral.integral_Ici_sub_Ici' hi'
    (hi'.mono_set (Ici_subset_Ici.mpr hx.2))
  rw [terminalValue_eq_integral hp.continuousOn hE.continuousOn hf.continuousOn
    (fun s _ => hp0 s) hx]
  exact sub_eq_of_eq_add ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

theorem raySlope_sub_truncation {p E f : ℝ → ℝ} {L M x F : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hf : Continuous f) (hi : IntegrableOn (fun s => |E s| / p s) (Ici L))
    (hbound : ∀ s ∈ Ici L, |f s| ≤ F) (hx : x ∈ Icc L M) :
    raySlope p E f L x - terminalSlope p E f L M x =
      -(2 * p x) * ∫ s in Ici M, terminalSlopeKernel p L x s * E s * f s := by
  have hi' := (integrableOn_terminalKernels hp hp0 hE hf
    (hi.mono_set (Ici_subset_Ici.mpr hx.1))
    (fun s hs => hbound s (hx.1.trans hs)) L x le_rfl).2
  have he := intervalIntegral.integral_Ici_sub_Ici' hi'
    (hi'.mono_set (Ici_subset_Ici.mpr hx.2))
  rw [raySlope, terminalSlope_eq_integral, ← mul_sub]
  exact congrArg (fun z : ℝ => -(2 * p x) * z) (by linarith only [he])

theorem abs_rayValue_sub_truncation_le {p E f : ℝ → ℝ} {L M x F : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hf : Continuous f) (hi : IntegrableOn (fun s => |E s| / p s) (Ici L))
    (hbound : ∀ s ∈ Ici L, |f s| ≤ F) (hx : x ∈ Icc L M) :
    |rayValue p E f L x - terminalValue p E f L M x| ≤
      (∫ s in Ici M, |E s| / p s) * (F / 2) := by
  rw [rayValue_sub_truncation hp hp0 hE hf hi hbound hx]
  exact abs_setIntegral_kernel_product_le measurableSet_Ici
    (hi.mono_set (Ici_subset_Ici.mpr (hx.1.trans hx.2))) (fun s _ => hp0 s)
    (fun s hs => terminalKernel_bounds
      (monotone_action hp (fun t => (hp0 t).le) L (hx.2.trans hs)) (hp0 s))
    (fun s hs => hbound s (hx.1.trans (hx.2.trans hs)))

theorem abs_raySlope_sub_truncation_div_le {p E f : ℝ → ℝ} {L M x F : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hf : Continuous f) (hi : IntegrableOn (fun s => |E s| / p s) (Ici L))
    (hbound : ∀ s ∈ Ici L, |f s| ≤ F) (hx : x ∈ Icc L M) :
    |raySlope p E f L x - terminalSlope p E f L M x| / p x ≤
      (∫ s in Ici M, |E s| / p s) * F := by
  rw [raySlope_sub_truncation hp hp0 hE hf hi hbound hx,
    neg_mul, abs_neg, abs_two_mul_div (hp0 x)]
  have hb := abs_setIntegral_kernel_product_le measurableSet_Ici
    (hi.mono_set (Ici_subset_Ici.mpr (hx.1.trans hx.2))) (fun s _ => hp0 s)
    (fun s hs => terminalSlopeKernel_bounds
      (monotone_action hp (fun t => (hp0 t).le) L (hx.2.trans hs)) (hp0 s))
    (fun s hs => hbound s (hx.1.trans (hx.2.trans hs)))
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by ring)

end GiantVortex.TerminalWKB
end
