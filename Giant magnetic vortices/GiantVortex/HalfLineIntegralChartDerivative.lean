module

public import GiantVortex.HalfLineNonlinearMapBounds
public import GiantVortex.HalfLineMapAffine
public import GiantVortex.ContractiveChartDerivative
public import GiantVortex.HalfLineWeightedJetTrace
public import GiantVortex.HalfLineMapZero
public import GiantVortex.SmoothContractiveBallFixedPoints
public import GiantVortex.HalfLineWeightedJetComplete

/-! Amplitude derivatives of the literal half-line charts, with the uniform
Neumann bound in the original strong Gaussian norm. -/

noncomputable section
public section
open Set MeasureTheory
open scoped ContDiff
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K, ℝ)} :
    NormedSpace ℝ (WithLp 1 ((HalfLineC1.Jet K w dw) × (HalfLineC1.Jet K w dw))) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem exists_derivative_halfLine_integral_chart {K c p B BG β L ε : ℝ}
    {V d dp : ℝ → ℝ} {s : Set ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L) (hLm : 8/c^2+2/c ≤ L)
    (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x, d t/d x ≤ Real.exp (-(2*c)*(t^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ)))
    (hs : UniqueDiffOn ℝ s) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    let r := ε*(1+K)^(-p)
    let Eqn := fun C (z : State) => ∀ x,
      HalfLineC1.value z.fst x = C*d x +
        ScalarHalfLine.response d (companion d K)
          (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
      HalfLineC1.value z.snd x = ∫ t in Ici (x:ℝ), (t-x)*
        HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) t
    ∀ Z : ℝ → State, ContDiffOn ℝ 1 Z s →
      (∀ C ∈ s, ‖Z C‖ ≤ r/2 ∧ Eqn C (Z C)) →
      ∃ dZ : ℝ → State, ContinuousOn dZ s ∧ ∀ C ∈ s,
        HasDerivWithinAt Z (dZ C) s C ∧
        ‖dZ C‖ ≤ (3/2:ℝ)*(1+B)*(1+K)^(-p) := by
  intro ha w dw E State r Eqn Z hZ hEqn
  obtain ⟨P,hPs,hPv⟩ := exists_smooth_halfLine_map hK hc hp hcut hB hBG hd hdp hdK hpos hratio hjet G hG
  have hgauss : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hpos x hx)).trans_le ((show d x ≤ Real.exp (-(2*c)*(x^2-K^2)) from by
      simpa only [hdK,div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx))
  obtain ⟨v,hv,hvn⟩ := exists_halfLine_homogeneous hK hp hB hd
    (fun x hx => (hdp x hx).continuousWithinAt) hgauss
    (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hpos x hx)]))
  let vpair : State := WithLp.toLp 1 (v,(0:E))
  have hvpair : ‖vpair‖ = ‖v‖ := by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖v‖+‖(0:E)‖ = ‖v‖
    rw [norm_zero,add_zero]
  have haff := halfLine_map_affine
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne') G d v
    (fun x => (hv x).1) P hPv
  have hLip := halfLine_map_lipschitz_of_values hK hc hp hcut hB hBG hβ hε.le hL hLs hLm hlarge
    hd hdp hdK hpos hratio hjet G hG P hPv
  have hfix : ∀ C ∈ s, C • vpair+P (0,Z C) = Z C := by
    intro C hC
    rw [← haff C (Z C)]
    apply (WithLp.ext_iff 1).mpr
    exact Prod.ext
      (HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hPv C (Z C) x).1.trans ((hEqn C hC).2 x).1.symm))
      (HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hPv C (Z C) x).2.trans ((hEqn C hC).2 x).2.symm))
  have hQ : ContDiff ℝ 1 (fun z : State => P (0,z)) :=
    (hPs.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨dZ,hdZc,hdZ⟩ := exists_derivative_of_contractive_chart hs vpair
    (fun z => P (0,z)) hQ Z hZ
    (fun C hC => ((hEqn C hC).1).trans_lt (by
      have hr : 0 < r := mul_pos hε (by positivity)
      linarith only [hr])) hfix (hLip 0)
  refine ⟨dZ,hdZc,fun C hC => ⟨(hdZ C hC).1,?_⟩⟩
  calc
    ‖dZ C‖ ≤ (3/2:ℝ)*‖vpair‖ := (hdZ C hC).2.2.2
    _ ≤ (3/2:ℝ)*((1+B)*(1+K)^(-p)) := by
      rw [hvpair]
      exact mul_le_mul_of_nonneg_left hvn (by norm_num)
    _ = (3/2:ℝ)*(1+B)*(1+K)^(-p) := (mul_assoc _ _ _).symm

end GiantVortex.NonlinearLeft
end
