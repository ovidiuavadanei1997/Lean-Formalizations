module

public import GiantVortex.NormalizedScalarValueComparison
public import GiantVortex.ScalarJetComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint value and weighted-jet comparison on the inner logarithmic window. -/

public section
open Set
namespace GiantVortex

theorem normalized_scalar_window_comparison {f fp g gp : ℝ → ℝ} {K Λ A B R c : ℝ}
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R)
    (hfK : f K = 1) (hgK : g K = 1)
    (hfC : ContinuousOn f (Icc K Λ)) (hgC : ContinuousOn g (Icc K Λ))
    (hf : ∀ t ∈ Icc K Λ, 0 < f t) (hg : ∀ t ∈ Icc K Λ, 0 < g t)
    (hfd : ∀ t ∈ Ioo K Λ, HasDerivAt f (fp t) t)
    (hgd : ∀ t ∈ Ioo K Λ, HasDerivAt g (gp t) t)
    (hΔ : ContinuousOn (fun t => -fp t / f t - -gp t / g t) (Icc K Λ))
    (hsl : ∀ t ∈ Icc K Λ, |-fp t / f t| ≤ B * (1 + t))
    (hcomp : ∀ t ∈ Icc K Λ, |-fp t / f t - -gp t / g t| ≤ A / R * (1 + t) ^ 2)
    (hdecay : ∀ t ∈ Icc K Λ, g t ≤ Real.exp (-c * (t ^ 2 - K ^ 2)))
    (hsmall : A / R * (1 + Λ) ^ 3 ≤ 1) :
    ∀ η ∈ Icc K Λ,
      |f η - g η| + (1 + η)⁻¹ * |fp η - gp η| ≤
        ((2 * (1 + B) + 1) * A) / R * (1 + η) ^ 3 * Real.exp (-c * (η ^ 2 - K ^ 2)) := by
  intro η hη
  have hsub : Icc K η ⊆ Icc K Λ := fun _ ht => ⟨ht.1, ht.2.trans hη.2⟩
  have hsubo : Ioo K η ⊆ Ioo K Λ := fun _ ht => ⟨ht.1, ht.2.trans_le hη.2⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hη0 : 0 ≤ η := hK0.trans hη.1
  have hI := integral_quadratic_error_le hK0 hη.1 hA hR (hΔ.mono hsub)
    (fun t ht => hcomp t (hsub ht))
  have hsmallη : A / R * (1 + η) ^ 3 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hη.2]) 3) (div_nonneg hA hR.le)).trans hsmall
  have hratio := normalized_ratio_eq_exp_integral hη.1 hfK hgK
    (fun t ht => hf t (hsub ht)) (fun t ht => hg t (hsub ht))
    (hfC.mono hsub) (hgC.mono hsub)
    (fun t ht => hfd t (hsubo ht)) (fun t ht => hgd t (hsubo ht)) (hΔ.mono hsub)
  have hv := normalized_value_error_le (hg η hη) (hdecay η hη)
    (show 0 ≤ A / R * (1 + η) ^ 3 by positivity) hsmallη hratio hI
  have hv' : |f η - g η| ≤ (2 * A) / R * (1 + η) ^ 3 * Real.exp (-c * (η ^ 2 - K ^ 2)) := by
    convert hv using 1
    ring
  have hj := weighted_scalar_jet_error (hf η hη) (hg η hη)
    (show 1 ≤ 1 + η by linarith only [hη0]) hR hA hB
    (show 0 ≤ 2 * A by positivity) (hdecay η hη) (hsl η hη) (hcomp η hη) hv'
  convert hj using 1
  ring

end GiantVortex
end
