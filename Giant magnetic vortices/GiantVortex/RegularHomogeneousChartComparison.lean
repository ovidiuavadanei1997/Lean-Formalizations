module

public import GiantVortex.HomogeneousChartComparison

/-! Restrict the retained regular and model frames to the logarithmic window
and apply the physical homogeneous comparison without choosing a new rate. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem regular_homogeneous_chart_comparison {K T R c p Q B : ℝ}
    {d dp dm dmp : ℝ → ℝ} (hK : 1 ≤ K) (hKT : K < T) (hTR : T < R)
    (hRp : 0 < R) (hhalf : T ≤ R/2) (hc : 0 < c) (hp : 0 ≤ p)
    (hcut : p+2 ≤ c/2*K^2) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hdK : d K = 1) (hdmK : dm K = 1)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdpc : ContinuousOn dp (Icc K T))
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hregularjet : ∀ x : Ico K R, (x:ℝ) ≤ R/2 → |dp x| ≤ B*(1+(x:ℝ))*d x)
    (hregularratio : ∀ x y : Ico K R, (x:ℝ) ≤ (y:ℝ) →
      d y/d x ≤ Real.exp (-(4*c)*((y:ℝ)^2-(x:ℝ)^2)))
    (hmodel : ∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x)
    (hdmpc : ContinuousOn dmp (Ici K))
    (hjet : ∀ x ∈ Ici K, |dmp x| ≤ B*(1+x)*dm x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, dm s/dm x ≤ Real.exp (-(4*c)*(s^2-x^2)))
    (hcomp : ∀ x ∈ Icc K T, |-dp x/d x- -dmp x/dm x| ≤ Q/R*(1+x)^2)
    (hsmall : Q/R*(1+T)^3 ≤ 1)
    (v vm : IntervalC1.Jet K T)
    (hv : ∀ x, IntervalC1.value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x)
    (hvm : ∀ x, IntervalC1.value vm x = dm x) :
    IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c (p+2) (v-vm) ≤
      (2*(2*((2*(1+B)+1)*Q)+2*B+4)*(1+K))/R := by
  have hsub : Icc K T ⊆ Ico K R := fun x hx => ⟨hx.1,hx.2.trans_lt hTR⟩
  apply homogeneous_chart_comparison_of_slope hK hKT hRp (by linarith only [hhalf])
    hc hp hcut hQ hB hdK hdmK hd (fun x hx => (hmodel x hx.1).2.hasDerivWithinAt)
    hdpc (hdmpc.mono Icc_subset_Ici_self) hpos (fun x hx => (hmodel x hx.1).1)
  · intro x hx
    have hh := hregularratio ⟨K,le_rfl,hKT.trans hTR⟩ ⟨x,hsub hx⟩ hx.1
    simpa only [hdK,div_one] using hh
  · intro x hx
    have hh := hratio K le_rfl x hx.1
    simpa only [hdmK,div_one] using hh
  · exact fun x hx => hregularjet ⟨x,hsub hx⟩ (hx.2.trans hhalf)
  · exact fun x hx => hjet x hx.1
  · exact hcomp
  · exact hsmall
  · exact hv
  · exact hvm

end GiantVortex.NonlinearLeft
end
