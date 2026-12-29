module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary action and quotient estimates for the relative growing mode. -/

public section
open Set MeasureTheory
namespace GiantVortex.RecessiveSelection

/-- A positive symbol with a linear upper bound has a quadratic upper action
bound on every smaller overlap. -/
theorem action_bounds {p : ℝ → ℝ} {L T M η K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hMT : M ≤ T) (hη : η ∈ Icc L M)
    (hp : ContinuousOn p (Icc L T))
    (hpos : ∀ s ∈ Icc L T, 0 ≤ p s)
    (hupper : ∀ s ∈ Icc L T, p s ≤ K * s) :
    0 ≤ (∫ s in L..η, p s) ∧ (∫ s in L..η, p s) ≤ K * M ^ 2 := by
  have hsub : Icc L η ⊆ Icc L T := fun s hs => ⟨hs.1, hs.2.trans (hη.2.trans hMT)⟩
  have hM : 0 ≤ M := hL.trans (hη.1.trans hη.2)
  have hpc : ContinuousOn p (uIcc L η) := by
    rw [uIcc_of_le hη.1]
    exact hp.mono hsub
  refine ⟨intervalIntegral.integral_nonneg hη.1 (fun s hs => hpos s (hsub hs)), ?_⟩
  calc
    (∫ s in L..η, p s) ≤ ∫ _s in L..η, K * M :=
      intervalIntegral.integral_mono_on hη.1 hpc.intervalIntegrable intervalIntegrable_const
        (fun s hs => (hupper s (hsub hs)).trans
          (mul_le_mul_of_nonneg_left (hs.2.trans hη.2) hK))
    _ = (η - L) * (K * M) := by rw [intervalIntegral.integral_const]; rfl
    _ ≤ M * (K * M) := mul_le_mul_of_nonneg_right (by linarith only [hη.2, hL]) (mul_nonneg hK hM)
    _ = K * M ^ 2 := by ring

/-- The absolute coefficient bound and the normalized frame growth bound
combine once the recessive endpoint amplitude is bounded below by one. -/
theorem relative_pointwise_bound {A B d g dl gl E H : ℝ}
    (hd : 0 < d) (hdl : 0 < dl) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hA : 1 ≤ |A| * dl) (hB : |B| * gl ≤ H)
    (hgrowth : g * dl ≤ E * gl * d) :
    |B| * g / (|A| * d) ≤ E * H := by
  have hA0 : 0 < |A| := by
    by_contra h
    have hz : |A| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg A)
    rw [hz, zero_mul] at hA
    norm_num at hA
  apply (div_le_iff₀ (mul_pos hA0 hd)).mpr
  apply (mul_le_mul_iff_left₀ hdl).mp
  calc
    (|B| * g) * dl = |B| * (g * dl) := by ring
    _ ≤ |B| * (E * gl * d) := mul_le_mul_of_nonneg_left hgrowth (abs_nonneg B)
    _ = E * (|B| * gl) * d := by ring
    _ ≤ E * H * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hE) hd.le
    _ ≤ E * H * d * (|A| * dl) := le_mul_of_one_le_right (by positivity) hA
    _ = (E * H) * (|A| * d) * dl := by ring

end GiantVortex.RecessiveSelection
end
