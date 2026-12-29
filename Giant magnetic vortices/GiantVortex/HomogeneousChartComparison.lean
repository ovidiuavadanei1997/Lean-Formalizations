module

public import GiantVortex.LangerGaussianHomogeneousComparison
public import GiantVortex.NormalizedScalarWindowComparison

/-! The manuscript's normalized logarithmic-slope comparison implies the
physical homogeneous chart comparison at the retained common rate. -/

public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem homogeneous_chart_comparison_of_slope {K T R c p Q B : ℝ}
    {f fp g gp : ℝ → ℝ} (hK : 1 ≤ K) (hKT : K < T) (hR : 0 < R) (hTR : 2*T ≤ R)
    (hc : 0 < c) (hp : 0 ≤ p) (hcut : p+2 ≤ c/2*K^2) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hfK : f K = 1) (hgK : g K = 1)
    (hf : ∀ x ∈ Icc K T, HasDerivWithinAt f (fp x) (Icc K T) x)
    (hg : ∀ x ∈ Icc K T, HasDerivWithinAt g (gp x) (Icc K T) x)
    (hfpc : ContinuousOn fp (Icc K T)) (hgpc : ContinuousOn gp (Icc K T))
    (hfpos : ∀ x ∈ Icc K T, 0 < f x) (hgpos : ∀ x ∈ Icc K T, 0 < g x)
    (hfdecay : ∀ x ∈ Icc K T, f x ≤ Real.exp (-(4*c)*(x^2-K^2)))
    (hgdecay : ∀ x ∈ Icc K T, g x ≤ Real.exp (-(4*c)*(x^2-K^2)))
    (hfjet : ∀ x ∈ Icc K T, |fp x| ≤ B*(1+x)*f x)
    (hgjet : ∀ x ∈ Icc K T, |gp x| ≤ B*(1+x)*g x)
    (hcomp : ∀ x ∈ Icc K T, |-fp x/f x- -gp x/g x| ≤ Q/R*(1+x)^2)
    (hsmall : Q/R*(1+T)^3 ≤ 1)
    (v vm : Jet K T)
    (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*f x)
    (hvm : ∀ x : Icc K T, value vm x = g x) :
    IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c (p+2) (v-vm) ≤
      (2*(2*((2*(1+B)+1)*Q)+2*B+4)*(1+K))/R := by
  have hfc : ContinuousOn f (Icc K T) := fun x hx => (hf x hx).continuousWithinAt
  have hgc : ContinuousOn g (Icc K T) := fun x hx => (hg x hx).continuousWithinAt
  have hs := normalized_scalar_window_comparison hK hQ hB hR hfK hgK hfc hgc hfpos hgpos
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    ((hfpc.neg.div hfc (fun x hx => (hfpos x hx).ne')).sub
      (hgpc.neg.div hgc (fun x hx => (hgpos x hx).ne')))
    (fun x hx => by
      rw [abs_div,abs_neg,abs_of_pos (hfpos x hx)]
      exact (div_le_iff₀ (hfpos x hx)).mpr (hfjet x hx))
    hcomp hgdecay hsmall
  apply langer_gaussian_homogeneous_comparison hK hKT hR hTR hc hp hcut
    (show 0 ≤ (2*(1+B)+1)*Q by positivity) hB hf hg
    (fun x hx => by simpa only [abs_of_pos (hfpos x hx)] using hfdecay x hx)
    (fun x hx => by simpa only [abs_of_pos (hgpos x hx)] using hgdecay x hx)
    (fun x hx => (hgjet x hx).trans (mul_le_mul_of_nonneg_left (hgdecay x hx)
      (mul_nonneg hB (by linarith only [hK,show K ≤ x from hx.1])))) hs v vm hv hvm

end GiantVortex.NonlinearLeft
end
