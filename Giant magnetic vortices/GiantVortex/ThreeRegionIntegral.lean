module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exact nonnegative three-region split, without omitted endpoint terms. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem integral_Ioi_three_regions {f : ℝ → ℝ} {r ρ : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hr : 0 ≤ r) (hrρ : r ≤ ρ) :
    (∫ u in Ioi (0 : ℝ), f u) =
      (∫ u in Ioc (0 : ℝ) r, f u) + (∫ u in Ioc r ρ, f u) + (∫ u in Ioi ρ, f u) := by
  have h0ρ := hr.trans hrρ
  have hsplit : (∫ u in Ioi (0 : ℝ), f u) =
      (∫ u in Ioc (0 : ℝ) ρ, f u) + (∫ u in Ioi ρ, f u) := by
    rw [← Ioc_union_Ioi_eq_Ioi h0ρ]
    exact setIntegral_union
      (disjoint_left.mpr (fun u hu hv => (not_lt_of_ge hu.2) hv)) measurableSet_Ioi
      (hf.mono_set (fun _ hu => hu.1)) (hf.mono_set (Ioi_subset_Ioi h0ρ))
  have hfinite : (∫ u in Ioc (0 : ℝ) ρ, f u) =
      (∫ u in Ioc (0 : ℝ) r, f u) + (∫ u in Ioc r ρ, f u) := by
    rw [← Ioc_union_Ioc_eq_Ioc hr hrρ]
    exact setIntegral_union
      (disjoint_left.mpr (fun u hu hv => (not_lt_of_ge hu.2) hv.1)) measurableSet_Ioc
      (hf.mono_set (fun _ hu => hu.1)) (hf.mono_set (fun _ hu => hr.trans_lt hu.1))
  rw [hfinite] at hsplit
  exact hsplit

theorem three_region_integral_error_le {f : ℝ → ℝ} {r ρ bulk A B C : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hpos : ∀ u ∈ Ioi 0, 0 ≤ f u)
    (hcore : |(∫ u in Ioc (0 : ℝ) r, f u) - bulk| ≤ A)
    (hbridge : (∫ u in Ioc r ρ, f u) ≤ B)
    (htail : (∫ u in Ioi ρ, f u) ≤ C) :
    |(∫ u in Ioi (0 : ℝ), f u) - bulk| ≤ A + B + C := by
  have hb0 : 0 ≤ ∫ u in Ioc r ρ, f u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hpos u (hr.trans_lt hu.1)
  have ht0 : 0 ≤ ∫ u in Ioi ρ, f u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpos u ((hr.trans hrρ).trans_lt hu)
  rw [integral_Ioi_three_regions hf hr hrρ]
  rw [show (∫ u in Ioc (0 : ℝ) r, f u) + (∫ u in Ioc r ρ, f u) +
      (∫ u in Ioi ρ, f u) - bulk =
      ((∫ u in Ioc (0 : ℝ) r, f u) - bulk) + (∫ u in Ioc r ρ, f u) +
      (∫ u in Ioi ρ, f u) by ring]
  have h1 := abs_add_le ((∫ u in Ioc (0 : ℝ) r, f u) - bulk) (∫ u in Ioc r ρ, f u)
  have h2 := abs_add_le (((∫ u in Ioc (0 : ℝ) r, f u) - bulk) +
    (∫ u in Ioc r ρ, f u)) (∫ u in Ioi ρ, f u)
  rw [abs_of_nonneg hb0] at h1
  rw [abs_of_nonneg ht0] at h2
  linarith only [h1, h2, hcore, hbridge, htail]

end GiantVortex
end
