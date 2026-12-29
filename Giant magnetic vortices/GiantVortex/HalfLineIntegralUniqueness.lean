module

public import GiantVortex.HalfLineNonlinearMapBounds

/-! Uniqueness for arbitrary literal integral solutions in the original
sum-norm ball. No choice of constructed fixed point is imposed. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem halfLine_integral_unique {K c p B BG β L ε C : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L) (hLm : 8/c^2+2/c ≤ L)
    (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x, d t/d x ≤ Real.exp (-(2*c)*(t^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
      (HalfLineGaussian.derivativeWeight ha c p)
    let State := WithLp 1 (E × E)
    let Eqn := fun (z : State) => ∀ x,
      HalfLineC1.value z.fst x = C*d x +
        ScalarHalfLine.response d (companion d K)
          (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
      HalfLineC1.value z.snd x = ∫ t in Ici (x:ℝ), (t-x)*
        HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) t
    ∀ z u : State, ‖z‖ ≤ ε*(1+K)^(-p) → ‖u‖ ≤ ε*(1+K)^(-p) →
      Eqn z → Eqn u → z = u := by
  intro ha E State Eqn z u hz hu hze hue
  obtain ⟨P,_hPs,hP⟩ := exists_smooth_halfLine_map hK hc hp hcut hB hBG
    hd hdp hdK hpos hratio hjet G hG
  have hfix (v : State) (hv : Eqn v) : P (C,v) = v := by
    apply (WithLp.ext_iff 1).mpr
    apply Prod.ext
    · exact HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hP C v x).1.trans (hv x).1.symm)
    · exact HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
        (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
        (fun x => (hP C v x).2.trans (hv x).2.symm)
  have h := halfLine_map_lipschitz_of_values hK hc hp hcut hB hBG hβ hε hL hLs hLm hlarge
    hd hdp hdK hpos hratio hjet G hG P hP C z u hz hu
  rw [hfix z hze,hfix u hue] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith only [h,norm_nonneg (z-u)]

end GiantVortex.NonlinearLeft
end
