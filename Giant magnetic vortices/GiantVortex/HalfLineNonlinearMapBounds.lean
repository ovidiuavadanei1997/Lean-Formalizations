module

public import GiantVortex.HalfLineNonlinearMapSmooth
public import GiantVortex.HalfLineNonlinearContraction
public import GiantVortex.NonlinearLeftRadius
public import GiantVortex.NonlinearLeftBallBounds
import Mathlib.Tactic.Abel

/-! Quantitative original-ball bounds for any map with the actual half-line
Green formulas. These hypotheses are supplied by the smooth-map construction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem halfLine_map_lipschitz_of_values {K c p B BG β L ε : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L) (hLm : 8/c^2+2/c ≤ L)
    (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    let r := ε*(1+K)^(-p)
    ∀ P : ℝ × State → State,
      (∀ C z x,
        HalfLineC1.value (P (C,z)).fst x = C*d x +
          ScalarHalfLine.response d (companion d K)
            (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (P (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) →
      ∀ C z u, ‖z‖ ≤ r → ‖u‖ ≤ r → ‖P (C,z)-P (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖ := by
  intro ha w dw E State r P hP C z u hz hu
  have hgauss : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hpos x hx)).trans_le ((show d x ≤ Real.exp (-(2*c)*(x^2-K^2)) from by
      simpa only [hdK,div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx))
  obtain ⟨v,hv,_⟩ := exists_halfLine_homogeneous hK hp hB hd
    (fun x hx => (hdp x hx).continuousWithinAt) hgauss
    (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hpos x hx)]))
  let Q : State → E × E := fun t => ((P (C,t)).fst-C • v,(P (C,t)).snd)
  have hQ : ∀ t x,
      HalfLineC1.value (Q t).1 x = ScalarHalfLine.response d (companion d K)
        (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value t.fst) (HalfLineC1.value t.snd))) K x ∧
      HalfLineC1.value (Q t).2 x = ∫ s in Ici (x:ℝ), (s-x)*
        HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value t.fst) (HalfLineC1.value t.snd)) s := by
    intro t x
    refine ⟨?_,(hP C t x).2⟩
    change HalfLineC1.value ((P (C,t)).fst-C • v) x = _
    rw [HalfLineC1.value_sub,ContinuousMap.sub_apply,HalfLineC1.value_smul,
      ContinuousMap.smul_apply,smul_eq_mul,(hv x).1,(hP C t x).1,add_sub_cancel_left]
  have hcancel : ∀ t : State, C • v+(Q t).1 = (P (C,t)).fst := fun t => by
    dsimp only [Q]
    abel
  have hsmall : 6*L*BG*(1+K)^p*r/K+21*L*((1+K)^p)^2*r^2/K^2 ≤ 1/3 :=
    (radius_coefficient hK).trans_le (contraction_coefficient_le_third hK hL hlarge)
  have h := halfLine_map_sub_bound hK hc hp hcut hB hBG hβ hd hdp hdK hpos hratio hjet
    (mul_nonneg hε (by positivity)) hLs hLm G hG (C • v) z.fst z.snd u.fst u.snd (Q z) (Q u)
    ((WithLp.prod_norm_eq_of_L1 z).symm.trans_le hz)
    ((WithLp.prod_norm_eq_of_L1 u).symm.trans_le hu) (hQ z) (hQ u)
  rw [hcancel z,hcancel u] at h
  exact (WithLp.prod_norm_eq_of_L1 (P (C,z)-P (C,u))).trans_le
    ((h.trans (mul_le_mul_of_nonneg_right hsmall (add_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq
      (congrArg ((1/3:ℝ)*·) (WithLp.prod_norm_eq_of_L1 (z-u)).symm))

end GiantVortex.NonlinearLeft
end
