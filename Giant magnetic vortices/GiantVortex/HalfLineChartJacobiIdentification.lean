module

public import GiantVortex.HalfLineLinearizedMap
public import GiantVortex.ReflectedJacobiIntegralEquation
public import GiantVortex.ContractiveChartTangentUniqueness
public import GiantVortex.HalfLineNonlinearMapBounds
public import GiantVortex.HalfLineMapAffine

/-! The derivative of the same nonlinear chart equals any normalized
sharp-admissible Jacobi mode represented in the auxiliary jet space. -/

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
theorem halfLine_chart_derivative_eq_jacobi {K c p B L ε C : ℝ} (β : Ioo (0:ℝ) 4)
    {d dp : ℝ → ℝ} {s : Set ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p)
    (hcut : p ≤ (c/2)*K^2) (hB : 0 ≤ B) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L) (hLm : 8/c^2+2/c ≤ L)
    (hlarge : 3*(6*L*6*ε+21*L*ε^2) ≤ K)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (((β:ℝ)*x^2-β)*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x) (hdlim : Tendsto d atTop (𝓝 0))
    (hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x, d t/d x ≤ Real.exp (-(2*c)*(t^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (hC : C ∈ s) (hs : UniqueDiffWithinAt ℝ s C) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    let G : C(Ici K,ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),continuous_const.mul continuous_subtype_val⟩
    ∀ Z : ℝ → State, ∀ D : State, HasDerivWithinAt Z D s C →
    ‖Z C‖ ≤ (ε*(1+K)^(-p))/2 →
    (∀ t ∈ s, ∀ x : Ici K,
      HalfLineC1.value (Z t).fst x = t*d x+ScalarHalfLine.response d (companion d K)
        (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value (Z t).fst) (HalfLineC1.value (Z t).snd))) K x ∧
      HalfLineC1.value (Z t).snd x = ∫ v in Ici (x:ℝ), (v-x)*
        HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value (Z t).fst) (HalfLineC1.value (Z t).snd)) v) →
    (∀ x : Ici K, HalfLineC1.value (Z C).fst x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
      Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value (Z C).snd x = (interfaceOrbit β).2 (-(x:ℝ))) →
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U → U.1 (-K) = 1 →
    ∀ h k : E, (∀ x : Ici K,
      HalfLineC1.value h x = U.1 (-(x:ℝ)) ∧ HalfLineC1.velocity h x = -deriv U.1 (-(x:ℝ)) ∧
      HalfLineC1.value k x = U.2 (-(x:ℝ)) ∧ HalfLineC1.velocity k x = -deriv U.2 (-(x:ℝ))) →
    D = WithLp.toLp 1 (h,k) := by
  intro ha w dw E State G Z D hD hnorm hEq hphase U hU hUK h k hcoords
  have hG : ∀ x : Ici K, |G x| ≤ 6*(1+(x:ℝ)) := by
    intro x
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK).trans x.property
    have hsqrt : Real.sqrt (β:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num,by nlinarith only [β.property.2]⟩
    exact (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)).trans_le
      ((mul_le_mul_of_nonneg_right hsqrt hx).trans (by linarith only [hx]))
  obtain ⟨P,hPs,hPv,hPderiv⟩ := exists_linearized_halfLine_map hK hc hp hcut hB
    (by norm_num) hd hdp hdK hpos hratio hjet G hG
  have hgauss : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hpos x hx)).trans_le ((show d x ≤ Real.exp (-(2*c)*(x^2-K^2)) from by
      simpa only [hdK,div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx))
  obtain ⟨v,hv,_hvn⟩ := exists_halfLine_homogeneous hK hp hB hd
    (fun x hx => (hdp x hx).continuousWithinAt) hgauss
    (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hpos x hx)]))
  let vpair : State := WithLp.toLp 1 (v,0)
  let Q : State → State := fun z => P (0,z)
  let A := fderiv ℝ Q (Z C)
  have hQs : ContDiff ℝ 1 Q := (hPs.of_le (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)
  have haff := halfLine_map_affine (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne') G d v (fun x => (hv x).1) P hPv
  have hfix : ∀ t ∈ s, t • vpair+Q (Z t) = Z t := by
    intro t ht
    rw [← haff]
    apply (WithLp.ext_iff 1).mpr
    apply Prod.ext
    · exact HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hPv t (Z t) x).1.trans (hEq t ht x).1.symm)
    · exact HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hPv t (Z t) x).2.trans (hEq t ht x).2.symm)
  let u : State := WithLp.toLp 1 (h,k)
  obtain ⟨Fs,Fm,hFs,hAv⟩ := hPderiv (Z C) u
  have huEq := reflected_jacobi_integral_equation β hK hc hp hcut hB hd hdp hdK hpos hdlim hratio hjet
    (Z C).fst (Z C).snd h k hphase U hU hcoords Fs Fm hFs
  have hu : u = vpair+A u := by
    apply (WithLp.ext_iff 1).mpr
    apply Prod.ext
    · apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      intro x
      change HalfLineC1.value h x = HalfLineC1.value (v+(A u).fst) x
      rw [HalfLineC1.value_add,ContinuousMap.add_apply,(hv x).1,(hAv x).1]
      simpa only [hUK,one_mul] using (huEq x).1
    · apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      intro x
      change HalfLineC1.value k x = HalfLineC1.value ((0:E)+(A u).snd) x
      rw [zero_add,(hAv x).2]
      exact (huEq x).2
  apply chart_derivative_eq_linearized_solution hC hs vpair Q Z D u hD A
    ((hQs.differentiable_one _).hasFDerivAt) hfix
    (hnorm.trans_lt (by
      have hr : 0 < ε*(1+K)^(-p) := mul_pos hε (Real.rpow_pos_of_pos (by linarith only [hK]) _)
      linarith only [hr]))
    (fun z y hz hy => halfLine_map_lipschitz_of_values hK hc hp hcut hB (by norm_num)
      ((abs_of_pos β.property.1).trans_le β.property.2.le) hε.le hL hLs hLm hlarge
      hd hdp hdK hpos hratio hjet G hG P hPv 0 z y hz hy) hu

end GiantVortex.NonlinearLeft
end
