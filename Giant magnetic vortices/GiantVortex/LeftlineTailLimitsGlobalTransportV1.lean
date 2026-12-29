module

public import GiantVortex.PrivateWeberRawUniqueness
public import GiantVortex.WeberActualModelKernel

/-! Transport the actual scalar normalization and BOTH independent magnetic
limits from a closed ray to the literal global coordinates preserved by IVP. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LeftlineTailLimitsGlobalTransportV1

open WeberActualModelKernel

/-- Exact coordinate preservation on the entire tail transports a finite
scalar ratio and both zero magnetic traces, including arbitrary scalar zero. -/
theorem global_left_limits_of_actual_tail
    {b A : ℝ} (ξ ψ ψp : C(Iic b, ℝ))
    (M : ℝ → ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ))
    (hstate : ∀ y : Iic b,
      U.1 y.val = ξ y ∧ U.2 y.val = ψ y ∧ deriv U.2 y.val = ψp y)
    (hξ : Tendsto (fun y : Iic b => ξ y / M y.val)
      (comap (fun y : Iic b => y.val) atBot) (𝓝 A))
    (hψ : Tendsto ψ (comap (fun y : Iic b => y.val) atBot) (𝓝 0))
    (hψp : Tendsto ψp (comap (fun y : Iic b => y.val) atBot) (𝓝 0)) :
    Tendsto (fun y => U.1 y / M y) atBot (𝓝 A) ∧
      Tendsto U.2 atBot (𝓝 0) ∧
      Tendsto (deriv U.2) atBot (𝓝 0) := by
  have hNorm := PrivateWeberRawUniqueness.normalization_to_ambient ξ M hξ
  have hPsi := hψ.comp (PrivateWeberRawUniqueness.min_retraction_tendsto b)
  have hPsip := hψp.comp (PrivateWeberRawUniqueness.min_retraction_tendsto b)
  refine ⟨?_, ?_, ?_⟩
  · apply hNorm.congr'
    filter_upwards [eventually_le_atBot b] with t ht
    have he : (⟨min t b, min_le_right t b⟩ : Iic b) = ⟨t, ht⟩ := Subtype.ext (min_eq_left ht)
    rw [he, (hstate ⟨t, ht⟩).1]
  · apply hPsi.congr'
    filter_upwards [eventually_le_atBot b] with t ht
    change ψ ⟨min t b, min_le_right t b⟩ = U.2 t
    have he : (⟨min t b, min_le_right t b⟩ : Iic b) = ⟨t, ht⟩ := Subtype.ext (min_eq_left ht)
    rw [he, (hstate ⟨t, ht⟩).2.1]
  · apply hPsip.congr'
    filter_upwards [eventually_le_atBot b] with t ht
    change ψp ⟨min t b, min_le_right t b⟩ = deriv U.2 t
    have he : (⟨min t b, min_le_right t b⟩ : Iic b) = ⟨t, ht⟩ := Subtype.ext (min_eq_left ht)
    rw [he, (hstate ⟨t, ht⟩).2.2]

end GiantVortex.LeftlineTailLimitsGlobalTransportV1

end
