module

public import GiantVortex.ScalarRiccatiDifference
public import GiantVortex.BackwardGaussianErrorBound
import Mathlib.Tactic.Positivity

/-! The manuscript's finite-terminal Riccati comparison for classical positive
solutions, retaining the endpoint contribution explicitly. -/

public section
open Set
namespace GiantVortex

theorem scalar_riccati_comparison {f fp g gp V W : ℝ → ℝ} {K T c A B R : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A) (hR : 0 < R)
    (hfC : ContinuousOn f (Icc K T)) (hfpC : ContinuousOn fp (Icc K T))
    (hgC : ContinuousOn g (Icc K T)) (hgpC : ContinuousOn gp (Icc K T))
    (hVW : ContinuousOn (fun t => V t - W t) (Icc K T))
    (hf : ∀ t ∈ Icc K T, 0 < f t) (hg : ∀ t ∈ Icc K T, 0 < g t)
    (hfd : ∀ t ∈ Ioo K T, HasDerivAt f (fp t) t)
    (hfpd : ∀ t ∈ Ioo K T, HasDerivAt fp (V t * f t) t)
    (hgd : ∀ t ∈ Ioo K T, HasDerivAt g (gp t) t)
    (hgpd : ∀ t ∈ Ioo K T, HasDerivAt gp (W t * g t) t)
    (hlower : ∀ t ∈ Icc K T, 2 * c * t ≤ -fp t / f t + -gp t / g t)
    (herr : ∀ t ∈ Icc K T, |V t - W t| ≤ A / R * (1 + t) ^ 3)
    (hterm : |-fp T / f T - -gp T / g T| ≤ B) :
    ∀ η ∈ Icc K T,
      |-fp η / f η - -gp η / g η| ≤
        A / R * (4 / c + 4 / c ^ 2) * (1 + η) ^ 2 +
          B * Real.exp (-c * (T ^ 2 - η ^ 2)) := by
  have hfc := hfpC.neg.div hfC (fun t ht => (hf t ht).ne')
  have hgc := hgpC.neg.div hgC (fun t ht => (hg t ht).ne')
  intro η hη
  have hsub : Icc η T ⊆ Icc K T := fun _ ht => ⟨hη.1.trans ht.1, ht.2⟩
  apply backward_gaussian_error_bound (hK.trans hη.1) hη.2 hc hA hR
    ((hfc.sub hgc).mono hsub) ((hfc.add hgc).mono hsub) (hVW.mono hsub)
    ?_ (fun t ht => hlower t (hsub ht)) (fun t ht => herr t (hsub ht)) hterm
  intro t ht
  have ho : t ∈ Ioo K T := ⟨hη.1.trans_lt ht.1, ht.2⟩
  have hcl : t ∈ Icc K T := ⟨ho.1.le, ho.2.le⟩
  exact riccati_difference_hasDerivAt (hfd t ho) (hfpd t ho) (hgd t ho) (hgpd t ho)
    (hf t hcl).ne' (hg t hcl).ne'

end GiantVortex
end
