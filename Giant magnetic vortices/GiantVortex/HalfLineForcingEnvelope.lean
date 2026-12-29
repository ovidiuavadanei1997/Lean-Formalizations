module

public import GiantVortex.HalfLineGaussianForcing
public import GiantVortex.GaussianMagneticHalfLine

/-! Continuous clamped forcing families and one actual integrable Gaussian
envelope, including its first moment. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex

theorem continuous_extend_family {A : Type*} [TopologicalSpace A] {K : ℝ}
    (F : A → C(Ici K,ℝ)) (hF : Continuous (fun t : A × Ici K => F t.1 t.2)) :
    Continuous (fun t : A × ℝ => HalfLineC1.extend (F t.1) t.2) := by
  exact hF.comp (continuous_fst.prodMk
    ((continuous_const.max continuous_snd).subtype_mk (fun t => le_max_left K t.2)))

set_option backward.isDefEq.respectTransparency false in
theorem exists_common_gaussian_forcing_envelope {K c p A : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ c/2*K^2) (hA : 0 ≤ A) :
    let ha : -1 < K := by linarith only [hK]
    ∃ b : C(ℝ,ℝ), IntegrableOn b (Ici K) ∧
      IntegrableOn (fun x => |x| * b x) (Ici K) ∧
      ∀ x : Ici K, b x = A*HalfLineGaussian.derivativeWeight ha c p x := by
  intro ha
  let dw := HalfLineGaussian.derivativeWeight ha c p
  let F : C(Ici K,ℝ) := A • dw
  let b := HalfLineC1.extend F
  have hF : ∀ x, |F x| ≤ A*dw x := by
    intro x
    change |A*dw x| ≤ A*dw x
    exact (abs_of_nonneg (mul_nonneg hA (HalfLineGaussian.derivativeWeight_pos ha c p x).le)).le
  have hb := GaussianHalfLine.forcing_integrable_and_first_moment hc hK hcut b.continuous.continuousOn
    (HalfLineGaussian.forcing_bound_extend ha F hF)
  refine ⟨b,hb.1,?_,fun x => HalfLineC1.extend_coe F x⟩
  exact hb.2.congr_fun (fun x hx => by
    rw [abs_of_nonneg ((zero_le_one.trans hK).trans hx)]) measurableSet_Ici

end GiantVortex
end
