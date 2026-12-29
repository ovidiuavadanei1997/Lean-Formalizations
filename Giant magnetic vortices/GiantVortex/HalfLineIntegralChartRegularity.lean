module

public import GiantVortex.HalfLineNonlinearMapBounds
public import GiantVortex.HalfLineMapZero
public import GiantVortex.SmoothContractiveBallFixedPoints
public import GiantVortex.HalfLineWeightedJetComplete

/-! C¹ dependence of the half-line integral fixed points, with unrestricted
uniqueness in the original weighted ball. All smoothness is proved from the
spatial frame and the literal Green maps. -/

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
theorem exists_contDiffOn_halfLine_integral_fixedPoints {K c p B BG β L ε : ℝ}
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
    (hphase : ∀ C ∈ s, |C| * (4+2*B) ≤ ε/3) :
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
    ∃ Z : ℝ → State, ContDiffOn ℝ 1 Z s ∧ ∀ C ∈ s,
      ‖Z C‖ ≤ r/2 ∧ Eqn C (Z C) ∧
      ∀ z : State, ‖z‖ ≤ r → Eqn C z → z = Z C := by
  intro ha w dw E State r Eqn
  obtain ⟨P,hPs,hPv⟩ := exists_smooth_halfLine_map hK hc hp hcut hB hBG hd hdp hdK hpos hratio hjet G hG
  have hgauss : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hpos x hx)).trans_le ((show d x ≤ Real.exp (-(2*c)*(x^2-K^2)) from by
      simpa only [hdK,div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx))
  obtain ⟨v,hv,hvn⟩ := exists_halfLine_homogeneous hK hp hB hd
    (fun x hx => (hdp x hx).continuousWithinAt) hgauss
    (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hpos x hx)]))
  have hPzero := halfLine_map_zero_norm
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne') G d v
    (fun x => (hv x).1) P hPv
  have hzero : ∀ C ∈ s, ‖P (C,0)‖ ≤ r/3 := by
    intro C hC
    calc
      ‖P (C,0)‖ = |C| * ‖v‖ := hPzero C
      _ ≤ |C| * ((4+2*B)*(1+K)^(-p)) := mul_le_mul_of_nonneg_left
        (hvn.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity))) (abs_nonneg C)
      _ = (|C| * (4+2*B))*(1+K)^(-p) := by ring
      _ ≤ (ε/3)*(1+K)^(-p) := mul_le_mul_of_nonneg_right (hphase C hC) (by positivity)
      _ = r/3 := by dsimp only [r]; ring
  have hLip := halfLine_map_lipschitz_of_values hK hc hp hcut hB hBG hβ hε.le hL hLs hLm hlarge
    hd hdp hdK hpos hratio hjet G hG P hPv
  obtain ⟨Z,hZs,hZ⟩ := exists_contDiffOn_ball_fixedPoints (hPs.of_le (by norm_num))
    (show 0 < r from mul_pos hε (by positivity)) hzero (fun C _ => hLip C)
  have hiff : ∀ C (z : State), P (C,z) = z ↔ Eqn C z := by
    intro C z
    constructor
    · intro h x
      have hv := hPv C z x
      rw [h] at hv
      exact hv
    · intro hz
      apply (WithLp.ext_iff 1).mpr
      exact Prod.ext
        (HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
          (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
          (fun x => (hPv C z x).1.trans (hz x).1.symm))
        (HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
          (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
          (fun x => (hPv C z x).2.trans (hz x).2.symm))
  exact ⟨Z,hZs,fun C hC => ⟨(hZ C hC).1,(hiff C (Z C)).mp (hZ C hC).2.1,
    fun z hn he => (hZ C hC).2.2 z hn ((hiff C z).mpr he)⟩⟩

end GiantVortex.NonlinearLeft
end
