module

public import GiantVortex.RadialAbsoluteValueVariation
import Mathlib.Tactic.Linarith

/-! Passing almost-everywhere statements from positive compact intervals to
the positive ray. The covering is countable. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.RadialVariation

theorem ae_positive_of_ae_compact {P : ℝ → Prop}
    (hP : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ x : ℝ, x ∈ Icc a b → P x) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), P x := by
  have hcover (n : ℕ) : ∀ᵐ x : ℝ,
      x ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) → P x := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith
    have hlower : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa only [one_div_one] using one_div_le_one_div_of_le (a := (1 : ℝ)) zero_lt_one hn1
    exact hP _ _ (one_div_pos.mpr (by linarith)) (hlower.trans hn1)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [ae_all_iff.2 hcover] with x hx hxpositive
  have hx0 : 0 < x := hxpositive
  obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
  have hxn : x ≤ (n : ℝ) := (le_max_left x (1 / x)).trans hn.le
  have hinvn : 1 / x ≤ (n : ℝ) := (le_max_right x (1 / x)).trans hn.le
  have hupper : x ≤ (n : ℝ) + 1 := by linarith
  have hinvupper : 1 / x ≤ (n : ℝ) + 1 := by linarith
  have hlower : 1 / ((n : ℝ) + 1) ≤ x := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hx0) hinvupper
  exact hx n ⟨hlower, hupper⟩

theorem abs_deriv_le_ae_positive {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), |deriv (fun y => |f y|) x| ≤ |deriv f x| :=
  ae_positive_of_ae_compact fun a b ha hab =>
    RadialFirstVariationOrdinary.ac_abs_deriv_le_ae_Icc hab (hf a b ha hab)

end GiantVortex.RadialVariation
end
