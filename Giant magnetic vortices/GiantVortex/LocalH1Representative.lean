module

public import GiantVortex.LocalH1Primitive
import Mathlib.Tactic.Linarith

/-! Ordinary unelaborated representative producer. The hypotheses spell out
local weak H1 data. Local absolute continuity and a classical derivative
representing the weak derivative are conclusions. No representative is chosen
as a public definition; the output gives its literal formula and constant.
-/

public section
open scoped ContDiff

open Set Function MeasureTheory Filter
open scoped Topology

namespace GiantVortex.RadialH1Ordinary

theorem local_h1_ac_representative_positive {u g : ℝ → ℝ}
    (hu : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp u 2 (volume.restrict (Icc a b)))
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp g 2 (volume.restrict (Icc a b)))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 → (∫ x : ℝ, u x * deriv ψ x) = -(∫ x : ℝ, g x * ψ x)) :
    ∃ C : ℝ,
      u =ᵐ[volume.restrict (Ioi 0)] (fun x : ℝ => C + ∫ t in 1..x, g t) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        AbsolutelyContinuousOnInterval (fun x : ℝ => C + ∫ t in 1..x, g t) a b) ∧
      ContinuousOn (fun x : ℝ => C + ∫ t in 1..x, g t) (Ioi 0) ∧
      deriv (fun x : ℝ => C + ∫ t in 1..x, g t) =ᵐ[volume.restrict (Ioi 0)] g := by
  have huLI := locallyIntegrableOn_of_local_l2_positive hu
  have hPregular := local_l2_primitive_regularity hg 0
  let P : ℝ → ℝ := fun x => ∫ t in 1..x, g t
  have hPcontinuous : ContinuousOn P (Ioi 0) := by
    simpa only [zero_add] using hPregular.2.1
  have hPLI : LocallyIntegrableOn P (Ioi 0) :=
    hPcontinuous.locallyIntegrableOn measurableSet_Ioi
  have hLI : LocallyIntegrableOn (fun x : ℝ => u x - P x) (Ioi 0) := by
    simpa only [Pi.sub_def] using huLI.sub hPLI
  have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 → (∫ x : ℝ, (u x - P x) * deriv ψ x) = 0 := by
    intro ψ hψ hψcompact hψsupport
    have hψderiv : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
    have hψderivcompact : HasCompactSupport (deriv ψ) := hψcompact.deriv
    have hψderivsupport : tsupport (deriv ψ) ⊆ Ioi (0 : ℝ) :=
      tsupport_deriv_subset.trans hψsupport
    have huψ : Integrable (fun x : ℝ => u x * deriv ψ x) := by
      simpa only [mul_comm] using
        integrable_mul_of_positive_test huLI hψderiv hψderivcompact hψderivsupport
    have hPψ : Integrable (fun x : ℝ => P x * deriv ψ x) := by
      simpa only [mul_comm] using
        integrable_mul_of_positive_test hPLI hψderiv hψderivcompact hψderivsupport
    simp_rw [sub_mul]
    rw [integral_sub huψ hPψ, hweak ψ hψ hψcompact hψsupport,
      local_l2_primitive_weak_identity hg hψ hψcompact hψsupport, sub_self]
  obtain ⟨C, hC⟩ := ae_constant_of_zero_weak_derivative_positive hLI hzero
  have hrepresentative : u =ᵐ[volume.restrict (Ioi 0)]
      (fun x : ℝ => C + ∫ t in 1..x, g t) := by
    filter_upwards [hC] with x hx
    change u x - P x = C at hx
    change u x = C + P x
    linarith only [hx]
  have hregular := local_l2_primitive_regularity hg C
  refine ⟨C, hrepresentative, hregular.1, hregular.2.1, ?_⟩
  have hderivIntervals (n : ℕ) : ∀ᵐ x : ℝ,
      x ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) →
        HasDerivAt (fun y : ℝ => C + ∫ t in 1..y, g t) (g x) x := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith
    have hlower : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa only [one_div_one] using one_div_le_one_div_of_le (a := (1 : ℝ)) zero_lt_one hn1
    exact hregular.2.2 _ _ (one_div_pos.mpr (by linarith)) (hlower.trans hn1)
  have hderivAll : ∀ᵐ x : ℝ, ∀ n : ℕ,
      x ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) →
        HasDerivAt (fun y : ℝ => C + ∫ t in 1..y, g t) (g x) x :=
    ae_all_iff.2 hderivIntervals
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [hderivAll] with x hx hxpositive
  have hx0 : 0 < x := hxpositive
  obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
  have hxn : x ≤ (n : ℝ) := (le_max_left x (1 / x)).trans hn.le
  have hinvn : 1 / x ≤ (n : ℝ) := (le_max_right x (1 / x)).trans hn.le
  have hupper : x ≤ (n : ℝ) + 1 := by linarith
  have hinvupper : 1 / x ≤ (n : ℝ) + 1 := by linarith
  have hlower : 1 / ((n : ℝ) + 1) ≤ x := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hx0) hinvupper
  exact (hx n ⟨hlower, hupper⟩).deriv

end GiantVortex.RadialH1Ordinary

end
