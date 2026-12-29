module

public import GiantVortex.FiniteWeberModelEquation
public import GiantVortex.FiniteWeberModelKernelNormalization
public import GiantVortex.FiniteWeberRescaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalization of the two actual corrected solutions on a finite interval. -/

public section
open Set
open GiantVortex.FiniteWeberNormalization GiantVortex.FiniteWeberBasis
open GiantVortex.FiniteWeberModelKernel
namespace GiantVortex.FiniteWeber

theorem exists_frame_of_corrected_solutions {a b δ : ℝ}
    (p V w_d w_g : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x)
    (hV : ContinuousOn V (Icc a b)) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hpp : ∀ x ∈ Icc a b, |derivWithin p (Icc a b) x| / p x ^ 2 ≤ δ)
    (hwd : ContDiffOn ℝ 2 w_d (Icc a b)) (hwg : ContDiffOn ℝ 2 w_g (Icc a b))
    (hwdB : ∀ x ∈ Icc a b, |w_d x| ≤ δ ∧ |derivWithin w_d (Icc a b) x| / p x ≤ 2 * δ)
    (hwgB : ∀ x ∈ Icc a b, |w_g x| ≤ δ ∧ |derivWithin w_g (Icc a b) x| / p x ≤ 2 * δ)
    (hterminal : w_d b = 0 ∧ derivWithin w_d (Icc a b) b = 0)
    (hinitial : w_g a = 0 ∧ derivWithin w_g (Icc a b) a = 0)
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin (fun t => model p a (-1) 1 t * (1 + w_d t)) (Icc a b))
        (Icc a b) x = V x * (model p a (-1) 1 x * (1 + w_d x)))
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin (fun t => model p a 1 (1 / 2) t * (1 + w_g t)) (Icc a b))
        (Icc a b) x = V x * (model p a 1 (1 / 2) x * (1 + w_g x))) :
    ∃ d g e_d e_g : ℝ → ℝ,
      ContDiffOn ℝ 2 d (Icc a b) ∧ ContDiffOn ℝ 2 g (Icc a b) ∧
      ContDiffOn ℝ 1 e_d (Icc a b) ∧ ContDiffOn ℝ 1 e_g (Icc a b) ∧
      (∀ x ∈ Icc a b,
        derivWithin (derivWithin d (Icc a b)) (Icc a b) x = V x * d x ∧
        derivWithin (derivWithin g (Icc a b)) (Icc a b) x = V x * g x ∧
        d x * derivWithin g (Icc a b) x - derivWithin d (Icc a b) x * g x = 1 ∧
        0 < d x ∧ 0 < g x ∧
        d x = model p a (-1) 1 x * (1 + e_d x) ∧
        g x = model p a 1 (1 / 2) x * (1 + e_g x) ∧
        |e_d x| + |e_g x| + |derivWithin e_d (Icc a b) x| / p x +
          |derivWithin e_g (Icc a b) x| / p x +
          |derivWithin d (Icc a b) x / (p x * model p a (-1) 1 x) + 1| +
          |derivWithin g (Icc a b) x / (p x * model p a 1 (1 / 2) x) - 1| ≤ 64 * δ) ∧
      d b = model p a (-1) 1 b ∧
      derivWithin d (Icc a b) b = derivWithin (model p a (-1) 1) (Icc a b) b ∧
      derivWithin g (Icc a b) a * model p a 1 (1 / 2) a =
        g a * derivWithin (model p a 1 (1 / 2)) (Icc a b) a ∧
      (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc a b) →
        (∀ x ∈ Icc a b, derivWithin (derivWithin F (Icc a b)) (Icc a b) x = V x * F x) →
        ∃! A : ℝ × ℝ, ∀ x ∈ Icc a b, F x = A.1 * d x + A.2 * g x) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let D := model p a (-1) 1
  let G := model p a 1 (1 / 2)
  let d := fun x => D x * (1 + w_d x)
  let g₀ := fun x => G x * (1 + w_g x)
  have hD : ContDiffOn ℝ 2 D (Icc a b) := contDiffOn_model p (-1) 1 hab hp hp0
  have hG : ContDiffOn ℝ 2 G (Icc a b) := contDiffOn_model p 1 (1 / 2) hab hp hp0
  have hd : ContDiffOn ℝ 2 d (Icc a b) := hD.mul (contDiffOn_const.add hwd)
  have hg₀ : ContDiffOn ℝ 2 g₀ (Icc a b) := hG.mul (contDiffOn_const.add hwg)
  have hdp : ∀ x ∈ Icc a b, derivWithin d (Icc a b) x =
      derivWithin D (Icc a b) x * (1 + w_d x) + D x * derivWithin w_d (Icc a b) x :=
    fun x hx => (((hD.differentiableOn (by norm_num) x hx).hasDerivWithinAt).mul
      (((hwd.differentiableOn (by norm_num) x hx).hasDerivWithinAt).const_add 1)).derivWithin
        (uniqueDiffOn_Icc hab x hx)
  have hgp : ∀ x ∈ Icc a b, derivWithin g₀ (Icc a b) x =
      derivWithin G (Icc a b) x * (1 + w_g x) + G x * derivWithin w_g (Icc a b) x :=
    fun x hx => (((hG.differentiableOn (by norm_num) x hx).hasDerivWithinAt).mul
      (((hwg.differentiableOn (by norm_num) x hx).hasDerivWithinAt).const_add 1)).derivWithin
        (uniqueDiffOn_Icc hab x hx)
  let c := 1 + w_d a - derivWithin w_d (Icc a b) a / (2 * p a)
  have hcb : |c - 1| ≤ 2 * δ ∧ 1 / 2 ≤ c :=
    normalization_constant_bounds (hp0 a ha) hδ hsmall (hwdB a ha).1 (hwdB a ha).2 rfl
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hcb.2
  let g := fun x => g₀ x / c
  let e_g := fun x => (1 + w_g x) / c - 1
  have hg : ContDiffOn ℝ 2 g (Icc a b) := hg₀.div_const c
  have heg : ContDiffOn ℝ 1 e_g (Icc a b) :=
    (((contDiffOn_const.add hwg).div_const c).sub contDiffOn_const).of_le (by norm_num)
  have hegp : ∀ x ∈ Icc a b,
      derivWithin e_g (Icc a b) x = derivWithin w_g (Icc a b) x / c :=
    fun x hx => (rescaled_error_hasDerivWithinAt
      ((hwg.differentiableOn (by norm_num) x hx).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc hab x hx)
  have hgODE' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = V x * g x :=
    ode_div_const c hgODE
  have hWmodel : D a * derivWithin G (Icc a b) a - derivWithin D (Icc a b) a * G a = 1 :=
    model_wronskian hab hp.continuousOn ha (hp0 a ha)
      ((hp.differentiableOn (by norm_num) a ha).hasDerivWithinAt)
  have hDG : D a * G a = 1 / (2 * p a) := model_recessive_growing_product (hp0 a ha)
  have hWraw : d a * derivWithin g₀ (Icc a b) a - derivWithin d (Icc a b) a * g₀ a = c := by
    simpa only [hdp a ha, hgp a ha, hinitial.1, hinitial.2, add_zero, mul_one, mul_zero, d, g₀, c]
      using (endpoint_wronskian (w := w_d a) (wp := derivWithin w_d (Icc a b) a) hWmodel hDG)
  have hW : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1 := by
    simpa only [g, derivWithin_div_const] using rescale_wronskian hc.ne' hWraw
  have hW_all : ∀ x ∈ Icc a b,
      d x * derivWithin g (Icc a b) x - derivWithin d (Icc a b) x * g x = 1 :=
    fun x hx => (wronskian_eq_on_Icc_of_contDiffOn hab V d g hd hg hdODE hgODE' hx ha).trans hW
  have hegb : ∀ x ∈ Icc a b,
      |e_g x| ≤ 6 * δ ∧ |derivWithin e_g (Icc a b) x| / p x ≤ 4 * δ := fun x hx => by
    simpa only [e_g, hegp x hx] using
      (rescaled_error_bounds (hp0 x hx) hδ hcb.2 hcb.1 (hwgB x hx).1 (hwgB x hx).2)
  have hdpos : ∀ x ∈ Icc a b, 0 < d x :=
    fun x hx => corrected_value_pos (model_pos zero_lt_one (hp0 x hx)) hsmall (hwdB x hx).1
  have hgpos : ∀ x ∈ Icc a b, 0 < g x :=
    fun x hx => rescaled_value_pos (model_pos (by norm_num) (hp0 x hx)) hsmall (hwgB x hx).1 hcb.2
  have hgvalue : ∀ x : ℝ, g x = G x * (1 + e_g x) :=
    fun x => rescaled_value_identity (G x) (w_g x) c
  have hdend : d b = D b ∧ derivWithin d (Icc a b) b = derivWithin D (Icc a b) b := by
    simpa only [hdp b hb, d] using
      (terminal_jet_identity (D := D b) (Dp := derivWithin D (Icc a b) b) hterminal.1 hterminal.2)
  have hgp_a : derivWithin g₀ (Icc a b) a = derivWithin G (Icc a b) a := by
    simpa only [hinitial.1, hinitial.2, add_zero, mul_one, mul_zero] using hgp a ha
  have hrobin₀ : derivWithin g₀ (Icc a b) a * G a = g₀ a * derivWithin G (Icc a b) a := by
    simpa only [g₀, hinitial.1, add_zero, mul_one] using
      (congrArg (fun z => z * G a) hgp_a).trans (mul_comm _ _)
  have hrobin : derivWithin g (Icc a b) a * G a = g a * derivWithin G (Icc a b) a := by
    simpa only [g, derivWithin_div_const] using (rescale_robin (c := c) hrobin₀)
  have hcoeff : ∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc a b) →
      (∀ x ∈ Icc a b, derivWithin (derivWithin F (Icc a b)) (Icc a b) x = V x * F x) →
      ∃! A : ℝ × ℝ, ∀ x ∈ Icc a b, F x = A.1 * d x + A.2 * g x :=
    fun F hF hFODE => existsUnique_coefficients hab V d g F hV hd hg hF hdODE hgODE' hFODE hW
  refine ⟨d, g, w_d, e_g, hd, hg, hwd.of_le (by norm_num), heg, ?_, hdend.1, hdend.2, hrobin, hcoeff⟩
  intro x hx
  have hdp' : derivWithin d (Icc a b) x =
      (-p x - derivWithin p (Icc a b) x / (2 * p x)) * D x * (1 + w_d x) +
        D x * derivWithin w_d (Icc a b) x := by
    simpa only [derivWithin_model p (-1) 1 hab (hp.differentiableOn (by norm_num)) hx (hp0 x hx),
      D, neg_one_mul] using hdp x hx
  have hgp' : derivWithin g (Icc a b) x =
      (p x - derivWithin p (Icc a b) x / (2 * p x)) * G x * (1 + e_g x) +
        G x * derivWithin e_g (Icc a b) x := by
    simpa only [one_mul] using
      (((hasDerivWithinAt_model p 1 (1 / 2) hp.continuousOn hx (hp0 x hx)
        ((hp.differentiableOn (by norm_num) x hx).hasDerivWithinAt)).mul
          ((heg.differentiableOn_one x hx).hasDerivWithinAt.const_add 1)).congr_of_mem
            (fun y _ => hgvalue y) hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hbound := six_error_bound_of_model_slopes (hp0 x hx)
    (model_pos (a := a) (σ := -1) zero_lt_one (hp0 x hx)).ne'
    (model_pos (a := a) (σ := 1) (show (0 : ℝ) < 1 / 2 by norm_num) (hp0 x hx)).ne'
    hδ hsmall (hpp x hx) (hwdB x hx).1 (hegb x hx).1 (hwdB x hx).2 (hegb x hx).2 hdp' hgp'
  exact ⟨hdODE x hx, hgODE' x hx, hW_all x hx, hdpos x hx, hgpos x hx, rfl, hgvalue x, hbound⟩

end GiantVortex.FiniteWeber
end
