module

public import GiantVortex.HalfLineChartJacobiIdentification
public import GiantVortex.LeftJacobiGaussianJets
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.PairNormInclusion
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization
public import GiantVortex.ActualScalarGaussianBoundsWeber
public import GiantVortex.NonlinearLeftCommonConstants
import Mathlib.Tactic.FinCases

/-! Identification of the tangent of the same strong chart with the exact
raw left Jacobi Cauchy line, retaining finite sharp Weber ratios and all
global competitors. Auxiliary weaker weights occur only inside the proof. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K,ℝ)} :
    NormedSpace ℝ (WithLp 1 (HalfLineC1.Jet K w dw × HalfLineC1.Jet K w dw)) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem exists_uniform_physical_tangent_line
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J)
    {c p ε : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
        (HalfLineGaussian.derivativeWeight ha c p)
      let State := WithLp 1 (E × E)
      ∀ β ∈ J,
      let Cph := (interfaceOrbit β).1 (-K)
      let I := {C : ℝ | |C-Cph| ≤ Cph/2}
      ∀ Z : ℝ → State, ∀ D : State, HasDerivWithinAt Z D I Cph →
      ‖Z Cph‖ ≤ (ε*(1+K)^(-p))/2 →
      (∀ C ∈ I, HalfLineC1.value (Z C).fst ⟨K,le_rfl⟩ = C ∧
        ∃ v q : ℝ → ℝ,
          (∀ x : Ici K, v x = HalfLineC1.velocity (Z C).fst x ∧
            q x = Real.sqrt (β:ℝ)+HalfLineC1.velocity (Z C).snd x) ∧
          ∀ x : Ici K,
            HasDerivWithinAt v (((Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value (Z C).snd x)^2-(β:ℝ))*
              HalfLineC1.value (Z C).fst x+(β:ℝ)*(HalfLineC1.value (Z C).fst x)^3) (Ici K) (x:ℝ) ∧
            HasDerivWithinAt q (2*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value (Z C).snd x)*
              (HalfLineC1.value (Z C).fst x)^2) (Ici K) (x:ℝ)) →
      (∀ x : Ici K,
        HalfLineC1.value (Z Cph).fst x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
        Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value (Z Cph).snd x = (interfaceOrbit β).2 (-(x:ℝ))) →
      Set.range (fun t : ℝ => t • HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ D) =
        {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
          (∃ A : ℝ, Tendsto (fun y => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β:ℝ)-1)/2)*Real.exp (-Real.sqrt (β:ℝ)*y^2/2))) atBot (𝓝 A)) ∧
          Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
          z = ![U.1 (-K),U.2 (-K),deriv U.1 (-K),deriv U.2 (-K)]} := by
  obtain ⟨Kjac,hKjac,hjac⟩ := exists_cutoff_left_admissible_gaussian_jets J hJ hp
  obtain ⟨Y,_hY,_cl,_hcl,_Cl,_hCl,hline⟩ := interface_left_line J hJ
  obtain ⟨m,hm,hmβ,B,hB,Kmodel,_hKmodel,hmodel⟩ :=
    ActualScalarGaussianBounds.exists_weber_estimates J hJ
  let cw := min c (m/16)
  have hcw : 0 < cw := lt_min hc (div_pos hm (by norm_num))
  have hcwc : cw ≤ c := min_le_left _ _
  have hcwm : 2*cw ≤ m/8 := by linarith only [min_le_right c (m/16)]
  let Kbase := max 4 (max Kjac (max Y Kmodel))
  obtain ⟨L,hL,_h1L,hLs,hLm,hconstants⟩ :=
    exists_common_nonlinear_constants (p := p) J hJ hcw zero_lt_one hB.le
      (show 4 ≤ Kbase from le_max_left _ _)
  obtain ⟨K₀,hK₀,hbase,hcutoff⟩ := hconstants ε hε
  refine ⟨K₀,(by norm_num : (1:ℝ) ≤ 4).trans hK₀,?_⟩
  intro K hK ha E State β hβ Cph I Z D hD hnorm hboundary hphase
  have hK1 : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 4).trans (hK₀.trans hK)
  have hbaseK : Kbase ≤ K := hbase.trans hK
  have hjacK : Kjac ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hbaseK
  have hYK : Y ≤ K :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hbaseK
  have hmodelK : Kmodel ≤ K :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hbaseK
  obtain ⟨hcutq,hlarge,_hphaseBound⟩ := hcutoff K hK
  have hcut : p ≤ cw/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  obtain ⟨d,dp,_hdc,_hdpc,hdK,hdlim,hdmodel,hratio0⟩ := hmodel K hmodelK β hβ
  have hd := fun x hx => (hdmodel x hx).2.1.hasDerivWithinAt (s := Ici K)
  have hdp := fun x hx => (hdmodel x hx).2.2.1.hasDerivWithinAt (s := Ici K)
  have hpos := fun x hx => (hdmodel x hx).1
  have hjet := fun x hx => (hdmodel x hx).2.2.2.2
  have hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x, d t/d x ≤ Real.exp (-(2*cw)*(t^2-x^2)) :=
    fun x hx t ht => (hratio0 x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hcwm
      ((zero_le_one.trans hK1).trans hx) ht)
  obtain ⟨R,hR,hRn⟩ := HalfLineGaussian.exists_rate_inclusion (p := p) (zero_le_one.trans hK1) hcwc
  obtain ⟨T,hT,hTn⟩ := exists_sum_pair_inclusion R hRn
  have hv (z : State) : HalfLineC1.value (T z).fst = HalfLineC1.value z.fst ∧
      HalfLineC1.value (T z).snd = HalfLineC1.value z.snd := by
    rw [(hT z).1,(hT z).2]
    exact ⟨ContinuousMap.ext (fun x => (hR z.fst x).1),ContinuousMap.ext (fun x => (hR z.snd x).1)⟩
  have hpv (z : State) : HalfLineC1.velocity (T z).fst = HalfLineC1.velocity z.fst ∧
      HalfLineC1.velocity (T z).snd = HalfLineC1.velocity z.snd := by
    rw [(hT z).1,(hT z).2]
    exact ⟨ContinuousMap.ext (fun x => (hR z.fst x).2),ContinuousMap.ext (fun x => (hR z.snd x).2)⟩
  have hph : 0 < Cph := ((interfaceOrbit_characterization β).2.1 (-K)).1
  have hCph : Cph ∈ I := by change |Cph-Cph| ≤ Cph/2; rw [sub_self,abs_zero]; linarith only [hph]
  have hI : I = Icc (Cph/2) (3*Cph/2) := by
    ext t
    simp only [I,mem_ofPred_eq,abs_le,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hs : UniqueDiffWithinAt ℝ I Cph := by
    apply (show UniqueDiffOn ℝ I from ?_) Cph hCph
    rw [hI]
    exact uniqueDiffOn_Icc (by linarith only [hph])
  obtain ⟨ell,_hellc,hell⟩ := hline K hYK
  obtain ⟨he0,hspace,_hdim,_he1,_he2,_he3⟩ := hell ⟨β,hβ⟩
  dsimp only at hspace
  have hmem : ell ⟨β,hβ⟩ ∈
      {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
        (∃ A : ℝ, Tendsto (fun y => U.1 y /
          (Real.rpow |y| ((Real.sqrt (β:ℝ)-1)/2)*Real.exp (-Real.sqrt (β:ℝ)*y^2/2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K),U.2 (-K),deriv U.1 (-K),deriv U.2 (-K)]} := by
    rw [hspace]
    exact Submodule.subset_span (mem_singleton _)
  obtain ⟨U,hU,hsharp,hmag,hmagp,hdata⟩ := hmem
  have hUK : U.1 (-K) = 1 := (congrArg (fun z : Fin 4 → ℝ => z 0) hdata).symm.trans he0
  have hgap : cw < Real.sqrt (β:ℝ)/2 := by
    linarith only [min_le_right c (m/16),hmβ β hβ,hm]
  obtain ⟨u,v,hcoords⟩ := hjac K hjacK β hβ cw hgap U hU hsharp hmag hmagp
  have hEq (t : ℝ) (ht : t ∈ I) :=
    (halfLine_integral_iff_nonlinear_boundary (C := t) hK1 hcw hp hcut hB.le β.property.1
      β.property.2.le hd hdp hdK hpos hdlim hratio hjet (T (Z t)).fst (T (Z t)).snd).mpr
      ⟨by rw [(hv (Z t)).1]; exact (hboundary t ht).1,
        by simpa only [(hv (Z t)).1,(hv (Z t)).2,(hpv (Z t)).1,(hpv (Z t)).2] using (hboundary t ht).2,
        (HalfLineGaussian.jet_limits ha hcw hp (T (Z t)).fst).1,
        (HalfLineGaussian.jet_limits ha hcw hp (T (Z t)).snd).1,
        (HalfLineGaussian.jet_limits ha hcw hp (T (Z t)).snd).2⟩
  have hident := halfLine_chart_derivative_eq_jacobi β hK1 hcw hp hcut hB.le hε hL.le hLs hLm hlarge
    hd hdp hdK hpos hdlim hratio hjet hCph hs (fun t => T (Z t)) (T D)
    (T.hasFDerivAt.comp_hasDerivWithinAt Cph hD) ((hTn (Z Cph)).trans hnorm) hEq
    (by simpa only [(hv (Z Cph)).1,(hv (Z Cph)).2] using hphase) U hU hUK u v hcoords
  have htrace : HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ D = ell ⟨β,hβ⟩ := by
    have htr : HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (T D) =
        HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ D := by
      rw [HalfLineC1.leftTraceCLM_apply,HalfLineC1.leftTraceCLM_apply,
        (hv D).1,(hv D).2,(hpv D).1,(hpv D).2]
    rw [← htr,hident,HalfLineC1.leftTraceCLM_apply,hdata]
    have hh := hcoords ⟨K,le_rfl⟩
    change ![HalfLineC1.value u ⟨K,le_rfl⟩,HalfLineC1.value v ⟨K,le_rfl⟩,
      -HalfLineC1.velocity u ⟨K,le_rfl⟩,-HalfLineC1.velocity v ⟨K,le_rfl⟩] = _
    rw [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,neg_neg,neg_neg]
  rw [htrace,hspace]
  ext z
  exact Submodule.mem_span_singleton.symm

end GiantVortex.NonlinearLeft
end
