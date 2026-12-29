module

public import GiantVortex.WeberActualVolterraDerivative

/-! Exact restriction bridges for the same physical model, perturbation,
bounded input, kernel, first primitive and Volterra integral on smaller rays. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberActualModelKernel

@[expose] def restrictContinuous {α : Type*} [TopologicalSpace α] {b c : ℝ}
    (hbc : b ≤ c) (f : C(Iic c, α)) : C(Iic b, α) :=
  f.comp ⟨(fun x => ⟨(x : ℝ), x.property.trans hbc⟩),
    continuous_subtype_val.subtype_mk _⟩

@[expose] def restrictBCF {b c : ℝ} (hbc : b ≤ c) (f : Iic c →ᵇ ℝ) : Iic b →ᵇ ℝ :=
  f.compContinuous ⟨(fun x => ⟨(x : ℝ), x.property.trans hbc⟩),
    continuous_subtype_val.subtype_mk _⟩

theorem restrictContinuous_apply {α : Type*} [TopologicalSpace α] {b c : ℝ}
    (hbc : b ≤ c) (f : C(Iic c, α)) (x : Iic b) :
    restrictContinuous hbc f x = f ⟨(x : ℝ), x.property.trans hbc⟩ := rfl

theorem restrictBCF_apply {b c : ℝ} (hbc : b ≤ c) (f : Iic c →ᵇ ℝ) (x : Iic b) :
    restrictBCF hbc f x = f ⟨(x : ℝ), x.property.trans hbc⟩ := rfl

theorem clamp_restrictContinuous_eq {b c t : ℝ} (hbc : b ≤ c)
    (f : C(Iic c, ℝ)) (ht : t ≤ b) :
    clamp (restrictContinuous hbc f) t = clamp f t := by
  rw [clamp_apply _ ht, clamp_apply f (ht.trans hbc)]
  rfl

theorem extendBCF_restrict_eq {b c t : ℝ} (hbc : b ≤ c)
    (f : Iic c →ᵇ ℝ) (ht : t ≤ b) :
    extendBCF (restrictBCF hbc f) t = extendBCF f t := by
  simp only [extendBCF, min_eq_left ht, min_eq_left (ht.trans hbc), restrictBCF_apply]

theorem kernel_restrict_eq {b c : ℝ} (hbc : b ≤ c) (D : C(Iic c, ℝ))
    {x : ℝ} (hx : x ≤ b) (t : ℝ) :
    kernel (restrictContinuous hbc D) x t = kernel D x t := by
  by_cases htx : t ≤ x
  · dsimp only [kernel]
    rw [clamp_restrictContinuous_eq hbc D (htx.trans hx)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only
    rw [clamp_restrictContinuous_eq hbc D (hs.2.trans hx)]
  · rw [kernel_eq_zero_of_lt _ (lt_of_not_ge htx), kernel_eq_zero_of_lt _ (lt_of_not_ge htx)]

theorem hasDerivWithinAt_clamp_restrict {b c x v : ℝ} (hbc : b ≤ c)
    (D : C(Iic c, ℝ)) (hx : x ≤ b)
    (hd : HasDerivWithinAt (clamp D) v (Iic c) x) :
    HasDerivWithinAt (clamp (restrictContinuous hbc D)) v (Iic b) x := by
  apply (hd.mono (Iic_subset_Iic.mpr hbc)).congr_of_mem ?_ hx
  intro y hy
  exact clamp_restrictContinuous_eq hbc D hy

theorem weighted_integrable_restrict {b c : ℝ} (hbc : b ≤ c)
    (q : C(Iic c, ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic c)) :
    IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ *
      |clamp (restrictContinuous hbc q) t|) (Iic b) := by
  apply (hq.mono_set (Iic_subset_Iic.mpr hbc)).congr_fun ?_ measurableSet_Iic
  intro t ht
  dsimp only
  rw [clamp_restrictContinuous_eq hbc q ht]

theorem first_integral_restrict {a b c x : ℝ} (hab : a ≤ b)
    (D : C(Iic c, ℝ)) (q : C(Iic b, ℝ)) (f : Iic b →ᵇ ℝ) (hx : x ≤ a) :
    (∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp (restrictContinuous hab q) t *
      extendBCF (restrictBCF hab f) t) =
    ∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t := by
  apply setIntegral_congr_fun measurableSet_Iic
  intro t ht
  dsimp only
  rw [clamp_restrictContinuous_eq hab q (ht.trans hx),
    extendBCF_restrict_eq hab f (ht.trans hx)]

theorem volterra_integral_restrict {a b c x : ℝ} (hab : a ≤ b)
    (D : C(Iic c, ℝ)) (q : C(Iic b, ℝ)) (f : Iic b →ᵇ ℝ) (hx : x ≤ a) :
    (∫ t : ℝ in Iic x, kernel D x t * clamp (restrictContinuous hab q) t *
      extendBCF (restrictBCF hab f) t) =
    ∫ t : ℝ in Iic x, kernel D x t * clamp q t * extendBCF f t := by
  apply setIntegral_congr_fun measurableSet_Iic
  intro t ht
  dsimp only
  rw [clamp_restrictContinuous_eq hab q (ht.trans hx),
    extendBCF_restrict_eq hab f (ht.trans hx)]

end GiantVortex.WeberActualModelKernel

end
