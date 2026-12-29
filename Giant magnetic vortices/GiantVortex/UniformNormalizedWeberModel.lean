module

public import GiantVortex.WeberAmbientTail
public import GiantVortex.ReflectedWeberNormalization
public import GiantVortex.WeberUniformParameters
public import GiantVortex.WeberScaledSlope
public import GiantVortex.WeberSlopeGrowth
public import GiantVortex.ScalarGaussianDecayRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform elementary bounds for the normalized decaying Weber model.
The model is produced from its characterized raw negative-ray state. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem exists_uniform_normalized_weber_model {m : ℝ} (hm : 0 < m) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ ν : ℝ, m ≤ ν → ν ≤ 2 → ∀ K : ℝ, K₀ ≤ K →
        ∃ d e : ℝ → ℝ, Continuous d ∧ Continuous e ∧ d K = 1 ∧
          Tendsto d atTop (𝓝 0) ∧
          (∀ η ∈ Ici K, 0 < d η ∧ HasDerivAt d (e η) η ∧
            HasDerivAt e ((ν ^ 2 * η ^ 2 - ν ^ 2) * d η) η ∧
            m / 4 * (1 + η) ≤ -e η / d η ∧ |-e η / d η| ≤ B * (1 + η)) ∧
          (∀ η ∈ Ici K, ∀ s ∈ Ici η,
            d s / d η ≤ Real.exp (-(m / 8) * (s ^ 2 - η ^ 2))) := by
  let B₀ : ℝ := 1 + 2 / m
  let σ₀ := Real.sqrt (2 * m)
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr (by positivity)
  let K₀ := max 2 (max (6 / σ₀) (2 * B₀ / m))
  have hK₀ : 1 ≤ K₀ := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨K₀, hK₀, 2 + B₀, by dsimp only [B₀]; positivity, ?_⟩
  intro ν hmν hν2 K hK
  have hν : 0 < ν := hm.trans_le hmν
  let σ := Real.sqrt (2 * ν)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hscale : σ ^ 2 = 2 * ν := Real.sq_sqrt (by positivity)
  have hσlo : σ₀ ≤ σ := Real.sqrt_le_sqrt (by linarith only [hmν])
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hcut : 6 < σ * K + 1 := by
    have hh : 6 / σ₀ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    have ht := (div_le_iff₀ hσ₀).mp hh
    have hmK := mul_le_mul_of_nonneg_right hσlo hK0
    linarith only [ht, hmK]
  let a := (ν - 1) / 2
  let κ := 1 + Real.sqrt (2 * ν) + 2 * Real.sqrt |a * (a - 1)|
  obtain ⟨_hκ, F, G, hFc, hGc, hFlim, hFG, hq⟩ := exists_ambient_weber_tail ⟨ν, hν⟩
  obtain ⟨ha, hac, hκ5⟩ := weber_cutoff_le_five hν hν2
  have hcutK : -σ * K < -κ := by change κ ≤ 5 at hκ5; linarith only [hcut, hκ5]
  obtain ⟨d, e, hdc, hec, hdK, hdlim, hde⟩ := reflected_weber_normalization hσ hscale hcutK
    hFc hGc (fun x hx => (hFG x hx).1) (fun x hx => (hFG x hx).2)
    (fun x hx => (hq x hx.le).1) hFlim
  have hlarge : 2 * B₀ / m ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hb0 : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hgrowth : ∀ η ∈ Ici K,
      m / 4 * (1 + η) ≤ -e η / d η ∧ |-e η / d η| ≤ (2 + B₀) * (1 + η) := by
    intro η hη
    have hη1 : 1 ≤ η := hK1.trans hη
    have hx : -σ * η < -κ :=
      (mul_le_mul_of_nonpos_left hη (neg_nonpos.mpr hσ.le)).trans_lt hcutK
    have herr := weber_scaled_slope_error hm hmν hσ hscale hη1 ha hac (hq _ hx.le).2
    rw [← mul_div_assoc, ← (hde η hη).2.2.2] at herr
    exact weber_slope_growth hm hmν hν2 hb0 hη1 (hlarge.trans hη) herr
  refine ⟨d, e, hdc, hec, hdK, hdlim, ?_, ?_⟩
  · intro η hη
    exact ⟨(hde η hη).1, (hde η hη).2.1, (hde η hη).2.2.1,
      (hgrowth η hη).1, (hgrowth η hη).2⟩
  · intro η hη s hs
    have hηs : η ≤ s := hs
    have hsK : K ≤ s := hη.trans hηs
    apply ScalarGaussianDecay.ratio_le_of_log_slope (K := K) (R := s + 1)
      (fun x hx => (hde x hx.1).2.1) (fun x hx => (hde x hx.1).1) ?_
      η ⟨hη, by linarith only [hηs]⟩ s ⟨hsK, by linarith⟩ hηs
    intro x hx
    have hh := (hgrowth x hx.1).1
    linarith only [hh, hm]

end GiantVortex
end
