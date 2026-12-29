module

public import GiantVortex.PrivateWeberNegativeRayExtension
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! The actual negative carrier is cofinal at minus infinity, and exact
agreement with the given closed-tail state transfers its supplied limit. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateNegativeRayTailLimit

theorem negative_ray_comap_atBot_neBot :
    NeBot (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) (atBot : Filter ℝ)) := by
  let r : ℝ → Iio (0 : ℝ) := fun t =>
    ⟨min t (-1), lt_of_le_of_lt (min_le_right t (-1)) (neg_lt_zero.mpr zero_lt_one)⟩
  have hr : Tendsto r (atBot : Filter ℝ)
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) := by
    apply tendsto_comap_iff.mpr
    change Tendsto (fun t : ℝ => min t (-1)) atBot atBot
    apply tendsto_atBot.mpr
    intro B
    filter_upwards [eventually_le_atBot B] with t ht
    exact (min_le_left t (-1)).trans ht
  exact hr.neBot

theorem negative_to_tail_tendsto (c : ℝ) :
    Tendsto (fun x : Iio (0 : ℝ) =>
      (⟨min (x : ℝ) c, min_le_right (x : ℝ) c⟩ : Iic c))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) (atBot : Filter ℝ))
      (comap (fun x : Iic c => (x : ℝ)) (atBot : Filter ℝ)) := by
  apply tendsto_comap_iff.mpr
  change Tendsto (fun x : Iio (0 : ℝ) => min (x : ℝ) c)
    (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) atBot
  have hv : Tendsto (fun x : Iio (0 : ℝ) => (x : ℝ))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) atBot := tendsto_comap
  apply tendsto_atBot.mpr
  intro B
  filter_upwards [hv.eventually (eventually_le_atBot B)] with x hx
  exact (min_le_left (x : ℝ) c).trans hx

theorem normalized_limit_of_tail_agreement (c : ℝ) (hc : c < 0)
    (U : C(Iic c, ℝ × ℝ)) (V : C(Iio (0 : ℝ), ℝ × ℝ))
    (hagrees : ∀ x : Iic c,
      V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩ = U x)
    (m : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun x : Iic c => (U x).1 / m (x : ℝ))
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 L)) :
    Tendsto (fun x : Iio (0 : ℝ) => (V x).1 / m (x : ℝ))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 L) := by
  let r : Iio (0 : ℝ) → Iic c := fun x =>
    ⟨min (x : ℝ) c, min_le_right (x : ℝ) c⟩
  have hr : Tendsto r
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot)
      (comap (fun x : Iic c => (x : ℝ)) atBot) := negative_to_tail_tendsto c
  have hv : Tendsto (fun x : Iio (0 : ℝ) => (x : ℝ))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) atBot := tendsto_comap
  have he : (fun x : Iio (0 : ℝ) => (U (r x)).1 / m (r x : ℝ)) =ᶠ[
      comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot]
      (fun x : Iio (0 : ℝ) => (V x).1 / m (x : ℝ)) := by
    filter_upwards [hv.eventually (eventually_le_atBot c)] with x hx
    simpa only [r, min_eq_left hx] using
      (congrArg (fun z : ℝ × ℝ => z.1 / m (x : ℝ))
        (hagrees ⟨(x : ℝ), hx⟩)).symm
  exact Filter.Tendsto.congr' he (hlim.comp hr)

end GiantVortex.PrivateNegativeRayTailLimit

end
