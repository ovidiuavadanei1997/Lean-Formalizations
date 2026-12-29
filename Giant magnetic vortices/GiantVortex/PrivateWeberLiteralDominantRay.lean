module

public import GiantVortex.PrivateWeberLiteralDominant
public import GiantVortex.PrivateWeberModelRay

/-! The literal dominant companion estimate on the exact closed-ray pullback filter. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGaussianLiteralDominant

theorem literal_weber_dominant_error_bound_on_ray (ν E : ℝ) (hν : 0 < ν) (hE : 0 ≤ E) :
    ∀ c : ℝ, c < 0 → ∀ u : ℝ → ℝ,
      ContinuousOn u (Iic c) →
      (∀ x ∈ Iic c, 0 < u x) →
      (∀ᶠ x : Iic c in comap (fun x : Iic c => (x : ℝ)) atBot,
        |u x / (|(x : ℝ)| ^ ((ν - 1) / 2) * exp (-((x : ℝ) ^ 2) / 4)) - 1| ≤
          E / |(x : ℝ)| ^ 2) →
      ∀ x0 : Iic c,
      ∀ᶠ x : Iic c in comap (fun x : Iic c => (x : ℝ)) atBot,
        |(u x * ∫ s in (x0 : ℝ)..(x : ℝ), (u s)⁻¹ ^ 2) /
          (-|(x : ℝ)| ^ (-((ν + 1) / 2)) * exp ((x : ℝ) ^ 2 / 4)) - 1| ≤
          (2 + 41 * E + 4 * ν) / |(x : ℝ)| ^ 2 := by
  intro c hc u huc hupos hrel x0
  have hmap : map (fun x : Iic c => (x : ℝ))
      (comap (fun x : Iic c => (x : ℝ)) atBot) = (atBot : Filter ℝ) := by
    rw [← Filter.atBot_Iic_eq c]
    exact Filter.map_val_Iic_atBot c
  have hambient : ∀ᶠ x : ℝ in atBot,
      |u x / (|x| ^ ((ν - 1) / 2) * exp (-(x ^ 2) / 4)) - 1| ≤ E / |x| ^ 2 := by
    rw [← hmap]
    exact hrel
  have hreflect : ∀ᶠ r : ℝ in atTop,
      |u (-r) / (r ^ ((ν - 1) / 2) * exp (-(r ^ 2) / 4)) - 1| ≤ E / r ^ 2 := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hambient,
      eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    simpa only [abs_neg, abs_of_pos hrpos, neg_sq] using hr
  have hmain := literal_weber_dominant_error_bound ν E hν hE c hc u huc hupos
    hreflect x0 x0.property
  have ht : Tendsto (fun x : Iic c => -(x : ℝ))
      (comap (fun x : Iic c => (x : ℝ)) atBot) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_comap
  filter_upwards [ht.eventually hmain] with x hx
  have hxneg : (x : ℝ) < 0 := x.property.trans_lt hc
  simpa only [neg_neg, neg_sq, abs_of_neg hxneg] using hx

end GiantVortex.PrivateGaussianLiteralDominant

end
