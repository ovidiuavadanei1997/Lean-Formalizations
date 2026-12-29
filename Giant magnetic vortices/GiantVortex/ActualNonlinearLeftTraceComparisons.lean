module

public import GiantVortex.ActualNonlinearLeftChartComparisons
public import GiantVortex.UniformPhaseIntervalLowerBound
public import GiantVortex.ChartEndpointComparison

/-! Uniform actual finite-to-limiting comparisons of the corrected profiles,
logarithmic scalar slope and physical Cauchy trace. The same limiting family
precedes the varying window; the trace bound is uniform on the full closed phase interval. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_actual_uniformly_compared_boundary_charts (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ Cder : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧ 0 < Cder ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let State := WithLp 1 (E × E)
      let _ : NormedSpace ℝ State := WithLp.instProdNormedSpace 1 ℝ E E
      let r := ε*(1+K)^(-p)
      let I := fun β : Ioo (0:ℝ) 4 =>
        {C : ℝ | |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2}
      ∃ Z dZ : J → ℝ → State, (∀ β : J,
        let Sol := fun C (z : State) =>
          ‖z‖ ≤ r ∧ HalfLineC1.value z.fst ⟨K,le_rfl⟩ = C ∧
          (∃ v q : ℝ → ℝ,
            (∀ x : Ici K, v x = HalfLineC1.velocity z.fst x ∧
              q x = Real.sqrt (β.val:ℝ)+HalfLineC1.velocity z.snd x) ∧
            ∀ x : Ici K,
              HasDerivWithinAt v (((Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)^2-(β.val:ℝ))*
                HalfLineC1.value z.fst x+(β.val:ℝ)*(HalfLineC1.value z.fst x)^3) (Ici K) (x:ℝ) ∧
              HasDerivWithinAt q (2*(Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)*
                (HalfLineC1.value z.fst x)^2) (Ici K) (x:ℝ)) ∧
          Tendsto (HalfLineC1.value z.fst) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.value z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.velocity z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)
        ContDiffOn ℝ 1 (Z β) (I β.val) ∧ ContinuousOn (dZ β) (I β.val) ∧ ∀ C ∈ I β.val,
          0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β.val) C ∧
          HasDerivWithinAt (fun t =>
            ![HalfLineC1.value (Z β t).fst ⟨K,le_rfl⟩,
              Real.sqrt (β.val:ℝ)*K+HalfLineC1.value (Z β t).snd ⟨K,le_rfl⟩,
              -HalfLineC1.velocity (Z β t).fst ⟨K,le_rfl⟩,
              -(Real.sqrt (β.val:ℝ)+HalfLineC1.velocity (Z β t).snd ⟨K,le_rfl⟩)])
            (HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ β C)) (I β.val) C ∧
          ‖dZ β C‖ ≤ Cder*(1+K)^(-p) ∧
          (∀ x : Ici K,
            |HalfLineC1.value (dZ β C).fst x|+|HalfLineC1.value (dZ β C).snd x|+
              (1+(x:ℝ))⁻¹*(|HalfLineC1.velocity (dZ β C).fst x|+|HalfLineC1.velocity (dZ β C).snd x|) ≤
              (Cder*(1+K)^(-p))*HalfLineGaussian.weight ha (c/2) p x) ∧
          ‖Z β C‖ ≤ r/2 ∧ Sol C (Z β C) ∧ ∀ z : State, Sol C z → z = Z β C) ∧
        ContinuousOn (fun t : J × ℝ =>
          ![HalfLineC1.value (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            Real.sqrt (t.1.val:ℝ)*K+HalfLineC1.value (Z t.1 t.2).snd ⟨K,le_rfl⟩,
            -HalfLineC1.velocity (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            -(Real.sqrt (t.1.val:ℝ)+HalfLineC1.velocity (Z t.1 t.2).snd ⟨K,le_rfl⟩)])
          {t | t.2 ∈ I t.1.val} ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ t.1 t.2))
          {t | t.2 ∈ I t.1.val} ∧
      (∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, ∀ hβ : β ∈ J,
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Λ := Clog*Real.sqrt (Real.log R)
        let Γ₀ : ℝ → ℝ := fun x => (n : ℝ)/(R-x)-n*(R-x)/R^2
        let V₀ : ℝ → ℝ := fun x => (Γ₀ x)^2-(β : ℝ)-1/(4*(R-x)^2)
        ∃ hKL : K < Λ, ∃ hLR : Λ < R, 2*Λ < R-1 ∧ ∃ D Dp : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKL.trans hLR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = Dp x) ∧
          (∀ x : Ico K R, 0 < D x ∧
            HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp (V₀ x*D x) (Ico K R) (x : ℝ)) ∧
          (∃ a : ℝ, 0 < a ∧ Tendsto
            (fun x : Ico K R => D x/(R-x)^((n : ℝ)+1/2))
            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
          let Sol := fun C (z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ) =>
            IntervalGaussian.jetNorm ha c p z.1+IntervalGaussian.jetNorm ha c p z.2 ≤ r ∧
            IntervalC1.value z.1 ⟨K,le_rfl,hKL.le⟩ = C ∧
            (∃ v q : ℝ → ℝ,
              (∀ x : Icc K Λ, v x = IntervalC1.velocity z.1 x ∧
                q x = (n:ℝ)/(R-x)^2+n/R^2+IntervalC1.velocity z.2 x) ∧
              ∀ x : Icc K Λ,
                HasDerivWithinAt v (IntervalC1.velocity z.1 x/(R-x)+
                  ((Γ₀ x+IntervalC1.value z.2 x)^2-β)*IntervalC1.value z.1 x+
                    (β:ℝ)*(IntervalC1.value z.1 x)^3) (Icc K Λ) (x:ℝ) ∧
                HasDerivWithinAt q (((n:ℝ)/(R-x)^2+n/R^2+IntervalC1.velocity z.2 x)/(R-x)+
                  (Γ₀ x+IntervalC1.value z.2 x)/(R-x)^2+
                    2*(Γ₀ x+IntervalC1.value z.2 x)*(IntervalC1.value z.1 x)^2) (Icc K Λ) (x:ℝ)) ∧
            (Real.sqrt (R-Λ)*IntervalC1.value z.1 ⟨Λ,hKL.le,le_rfl⟩)*dp Λ-
              (Real.sqrt (R-Λ)*IntervalC1.velocity z.1 ⟨Λ,hKL.le,le_rfl⟩-
                IntervalC1.value z.1 ⟨Λ,hKL.le,le_rfl⟩/(2*Real.sqrt (R-Λ)))*d Λ = 0 ∧
            IntervalC1.value z.2 ⟨Λ,hKL.le,le_rfl⟩ = 0 ∧
            IntervalC1.velocity z.2 ⟨Λ,hKL.le,le_rfl⟩ = 0
          ∃ Zn : ℝ → IntervalC1.Jet K Λ × IntervalC1.Jet K Λ,
            ContDiffOn ℝ 1 Zn (I β) ∧ (∀ C ∈ I β,
              IntervalGaussian.jetNorm ha c p (Zn C).1 +
                IntervalGaussian.jetNorm ha c p (Zn C).2 ≤ r/2 ∧
              Sol C (Zn C) ∧ (∀ z, Sol C z → z = Zn C) ∧
              (∀ x : Icc K Λ,
                |IntervalC1.value (Zn C).1 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity (Zn C).1 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                |IntervalC1.value (Zn C).2 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity (Zn C).2 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩| ≤
                  Ccmp/R*IntervalGaussian.weight ha (c/2) p x) ∧
              |IntervalC1.velocity (Zn C).1 ⟨K,le_rfl,hKL.le⟩/C-
                HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩/C| ≤ Ccmp/R ∧
              ‖(![IntervalC1.value (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  Γ₀ K+IntervalC1.value (Zn C).2 ⟨K,le_rfl,hKL.le⟩,
                  -IntervalC1.velocity (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  -((n:ℝ)/(R-K)^2+n/R^2+IntervalC1.velocity (Zn C).2 ⟨K,le_rfl,hKL.le⟩)] : Fin 4 → ℝ)-
                ![HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  Real.sqrt (β:ℝ)*K+HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩,
                  -HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  -(Real.sqrt (β:ℝ)+HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩)]‖ ≤ Ccmp/R) ∧
            (⨆ C : I β,
              ‖(![IntervalC1.value (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  Γ₀ K+IntervalC1.value (Zn C).2 ⟨K,le_rfl,hKL.le⟩,
                  -IntervalC1.velocity (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  -((n:ℝ)/(R-K)^2+n/R^2+IntervalC1.velocity (Zn C).2 ⟨K,le_rfl,hKL.le⟩)] : Fin 4 → ℝ)-
                ![HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  Real.sqrt (β:ℝ)*K+HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩,
                  -HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  -(Real.sqrt (β:ℝ)+HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩)]‖) ≤ Ccmp/R) := by
  obtain ⟨c,Clog₀,Cder,hc,hcβ,hClog₀,hCder,hfamily⟩ :=
    exists_actual_common_compared_boundary_charts J hJ hJo hp
  obtain ⟨A,hA,Na,hNa,haffine⟩ := exists_actual_affine_background_bounds J hJ hJo
  refine ⟨c,Clog₀,Cder,hc,hcβ,hClog₀,hCder,?_⟩
  intro ε hε
  obtain ⟨K₀,hK₀,hKfamily⟩ := hfamily ε hε
  refine ⟨K₀,hK₀,?_⟩
  intro K hK ha w dw E State inst r I
  obtain ⟨Z,dZ,hlim,hZjoint,hDjoint,hfinite⟩ := hKfamily K hK
  obtain ⟨δ,hδ,hδbound⟩ := exists_uniform_phase_interval_lower_bound J hJ K
  refine ⟨Z,dZ,hlim,hZjoint,hDjoint,?_⟩
  intro Clog hClog
  obtain ⟨Cbase,hCbase,Nb,hNb,hactual⟩ := hfinite Clog hClog
  let b := 1+K
  let Dpoint := Cbase*b^p
  let Dslope := b*Dpoint/δ
  let Dtrace := b*Dpoint+A*b^2
  let Ccmp := max Cbase (max Dslope Dtrace)+1
  have hCmpBase : Cbase ≤ Ccmp := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCmpSlope : Dslope ≤ Ccmp :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hCmpTrace : Dtrace ≤ Ccmp :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨Ccmp,hCbase.trans_le hCmpBase,max Nb Na,hNb.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Λ Γ₀ V₀
  obtain ⟨hR,_hq,hbackground⟩ := haffine β hβ n ((le_max_right _ _).trans hn) U hU hmin
  obtain ⟨hKL,hLR,hgeom,D,Dp,d,dp,hDK,hvalues,hjets,hFrob,Zn,hZs,hZ⟩ :=
    hactual β hβ n ((le_max_left _ _).trans hn) U hU hmin
  refine ⟨hKL,hLR,hgeom,D,Dp,d,dp,hDK,hvalues,hjets,hFrob,?_⟩
  intro Sol
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hb : 1 ≤ b := by dsimp only [b]; linarith only [hK1]
  have hDp : 0 ≤ Dpoint := mul_nonneg hCbase.le (Real.rpow_nonneg (zero_le_one.trans hb) _)
  have haff := hbackground K (zero_le_one.trans hK1) (by linarith only [hKL,hgeom])
  have hend : ∀ C ∈ I β,
|IntervalC1.velocity (Zn C).1 ⟨K,le_rfl,hKL.le⟩/C-
                HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩/C| ≤ Ccmp/R ∧
              ‖(![IntervalC1.value (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  Γ₀ K+IntervalC1.value (Zn C).2 ⟨K,le_rfl,hKL.le⟩,
                  -IntervalC1.velocity (Zn C).1 ⟨K,le_rfl,hKL.le⟩,
                  -((n:ℝ)/(R-K)^2+n/R^2+IntervalC1.velocity (Zn C).2 ⟨K,le_rfl,hKL.le⟩)] : Fin 4 → ℝ)-
                ![HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  Real.sqrt (β:ℝ)*K+HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩,
                  -HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨K,le_rfl⟩,
                  -(Real.sqrt (β:ℝ)+HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨K,le_rfl⟩)]‖ ≤ Ccmp/R := by
    intro C hC
    have hw : IntervalGaussian.weight ha (c/2) p ⟨K,le_rfl,hKL.le⟩ = b^p := by
      change (1+K)^p*Real.exp (-(c/2)*(K^2-K^2)) = (1+K)^p
      simp only [sub_self,mul_zero,Real.exp_zero,mul_one]
    have hh := (hZ C hC).2.2.2 ⟨K,le_rfl,hKL.le⟩
    rw [hw] at hh
    have he := physical_endpoint_comparison hb hR hDp hA.le hδ (hδbound β hβ C hC)
      haff.1 haff.2 (hh.trans_eq (by dsimp only [Dpoint]; ring))
    exact ⟨he.1.trans (div_le_div_of_nonneg_right hCmpSlope hR.le),
      he.2.trans (div_le_div_of_nonneg_right hCmpTrace hR.le)⟩
  refine ⟨Zn,hZs,?_,?_⟩
  · intro C hC
    refine ⟨(hZ C hC).1,(hZ C hC).2.1,(hZ C hC).2.2.1,?_,(hend C hC).1,(hend C hC).2⟩
    intro x
    exact ((hZ C hC).2.2.2 x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCmpBase hR.le) (IntervalGaussian.weight_pos ha (c/2) p x).le)
  · let : Nonempty (I β) := ⟨⟨(interfaceOrbit β).1 (-K),by
        change |(interfaceOrbit β).1 (-K)-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2
        rw [sub_self,abs_zero]
        exact div_nonneg (((interfaceOrbit_characterization β).2.1 (-K)).1.le) (by norm_num)⟩⟩
    exact ciSup_le (fun C : I β => (hend C C.property).2)

end GiantVortex.NonlinearLeft
end
