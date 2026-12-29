module

public import GiantVortex.ActualScalarComparisonInputs
public import GiantVortex.NormalizedRegularFrameUniqueness
public import GiantVortex.NormalizedWeberFrameUniqueness

/-! Uniform logarithmic-slope comparison for any retained normalized regular
and decaying Weber frames. The proof identifies the frames on their actual
domains, so it does not change the chart's previously chosen Gaussian rate.
The logarithmic cutoff is enlarged only through the uniform radius limit. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarComparisonInputs

theorem exists_retained_frame_slope_comparison (J : Set (Ioo (0:ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ Q : ℝ, 0 < Q ∧ ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ Clog : ℝ, Clog₀ ≤ Clog →
      ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β : Ioo (0:ℝ) 4, β ∈ J →
      ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let Λ := Clog*Real.sqrt (Real.log R)
      let V₀ : ℝ → ℝ := fun x => ((n:ℝ)/(R-x)-n*(R-x)/R^2)^2-(β:ℝ)-1/(4*(R-x)^2)
      2 < R ∧ K < Λ ∧ 2*Λ < R/2 ∧ Q/R*(1+Λ)^3 ≤ 1 ∧
      ∀ hKR : K < R, ∀ D E : C(Ico K R,ℝ), ∀ d dp : ℝ → ℝ,
      D ⟨K,le_rfl,hKR⟩ = 1 →
      (∀ x : Ico K R, d x = D x ∧ dp x = E x) →
      (∀ x : Ico K R, HasDerivWithinAt d (dp x) (Ico K R) (x:ℝ) ∧
        HasDerivWithinAt dp (V₀ x*D x) (Ico K R) (x:ℝ)) →
      (∃ a : ℝ, Tendsto (fun x : Ico K R => D x/(R-x)^((n:ℝ)+1/2))
        (comap (fun x : Ico K R => (x:ℝ)) (𝓝[<] R)) (𝓝 a)) →
      ∀ dm dmp : ℝ → ℝ, dm K = 1 → Tendsto dm atTop (𝓝 0) →
      (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
        HasDerivAt dmp (((β:ℝ)*x^2-β)*dm x) x) →
      ∀ x ∈ Icc K Λ, |-dp x/d x- -dmp x/dm x| ≤ Q/R*(1+x)^2 := by
  obtain ⟨c,hc,l,hl,B,hB,A,hA,Q,hQ,_hcβ,K₀,hK₀,Clog₀,hClog₀,hbase⟩ :=
    exists_comparison_inputs J hJ hJo
  refine ⟨Q,hQ,K₀,hK₀,Clog₀,(by positivity : 0 < 1+1/l).trans_le hClog₀,?_⟩
  intro K hK Clog hClog
  obtain ⟨N₁,hN₁,hframes⟩ := hbase Clog hClog K hK
  have hsmall : ∀ᶠ R : ℝ in atTop, Q/R*(1+Clog*Real.sqrt (Real.log R))^3 ≤ 1 := by
    have hh := ((logarithmic_window_cubic_tendsto_zero Clog).const_mul Q).eventually_lt_const
      (by simpa only [mul_zero] using (zero_lt_one : (0:ℝ) < 1))
    filter_upwards [hh] with R hR
    convert hR.le using 1
    ring
  obtain ⟨Nr,hNr,hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ hsmall
  refine ⟨max N₁ Nr,hN₁.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Λ V₀
  obtain ⟨em,emp,_hemc,_hempc,hemK,hemlim,hemstate,_hemratio,hactual⟩ := hframes β hβ
  obtain ⟨hR,hKL,hhalf,hKR₀,D₀,E₀,d₀,dp₀,hD₀K,hvalues₀,hjets₀,hlim₀,_hreg₀,_hratio₀,
    _hnorm₀,_hcoeff,hcompare,_hsmall₀,_hendpoint⟩ :=
    hactual n ((le_max_left _ _).trans hn) U hU hmin
  refine ⟨hR,hKL,hhalf,hr β hβ n ((le_max_right _ _).trans hn) U hU hmin,?_⟩
  intro hKR D E d dp hDK hvalues hjets hlim dm dmp hdmK hdmlim hdmstate x hx
  have hn1 : 1 ≤ n := (by norm_num : 1 ≤ 2).trans
    (hN₁.trans ((le_max_left _ _).trans hn))
  have hRpos : 0 < R := (by norm_num : (0:ℝ) < 2).trans hR
  have hreg := ActualScalarGaussianBounds.normalized_regular_frames_eq n hn1 β hRpos.ne' hKR
    D E D₀ E₀ d dp d₀ dp₀ hvalues hvalues₀ hjets
    (fun y => ⟨(hjets₀ y).1.congr_deriv (hvalues₀ y).2.symm,(hjets₀ y).2⟩)
    hlim (by obtain ⟨a,_ha,halim⟩ := hlim₀; exact ⟨a,halim⟩) hDK hD₀K
  have hmodel := ScalarHalfLine.normalized_weber_frames_eq β.property.1
    (fun y hy => ⟨(hdmstate y hy).2.1.hasDerivWithinAt,(hdmstate y hy).2.2.hasDerivWithinAt⟩)
    (fun y hy => ⟨(hemstate y hy).2.1.hasDerivWithinAt,(hemstate y hy).2.2.1.hasDerivWithinAt⟩)
    (fun y hy => (hdmstate y hy).1) hdmlim hemlim hdmK hemK
  have hxR : x < R := by linarith only [hx.2,hhalf,hRpos]
  rw [(hreg ⟨x,hx.1,hxR⟩).1,(hreg ⟨x,hx.1,hxR⟩).2,
    (hmodel x hx.1).1,(hmodel x hx.1).2]
  exact hcompare x hx

end GiantVortex.ActualScalarComparisonInputs
end
