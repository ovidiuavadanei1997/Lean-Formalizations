module

public import GiantVortex.FiniteWeberFrameFromCorrections
public import GiantVortex.FiniteWeberDefect
public import GiantVortex.FiniteWeberCorrection
public import GiantVortex.FiniteWeberVolterraCorrections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite WKB frames from the genuine Volterra corrections. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeber

theorem exists_frame {a b δ : ℝ}
    (p W : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x)
    (hW : ContinuousOn W (Icc a b)) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hpp : ∀ x ∈ Icc a b, |derivWithin p (Icc a b) x| / p x ^ 2 ≤ δ)
    (hmass : (∫ x in a..b, |W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x| / p x) ≤ δ) :
    ∃ d g e_d e_g : ℝ → ℝ,
      ContDiffOn ℝ 2 d (Icc a b) ∧ ContDiffOn ℝ 2 g (Icc a b) ∧
      ContDiffOn ℝ 1 e_d (Icc a b) ∧ ContDiffOn ℝ 1 e_g (Icc a b) ∧
      (∀ x ∈ Icc a b,
        derivWithin (derivWithin d (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * d x ∧
        derivWithin (derivWithin g (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * g x ∧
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
        (∀ x ∈ Icc a b, derivWithin (derivWithin F (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * F x) →
        ∃! A : ℝ × ℝ, ∀ x ∈ Icc a b, F x = A.1 * d x + A.2 * g x) := by
  let E := fun x => W x - Real.sqrt (p x) *
    derivWithin (derivWithin (fun y => (Real.sqrt (p y))⁻¹) (Icc a b)) (Icc a b) x
  have hE : ContinuousOn E (Icc a b) := continuousOn_amplitude_defect p W hab hp hp0 hW
  have hEeq : ∀ x ∈ Icc a b,
      E x = W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x :=
    fun x hx => amplitude_defect_eq p W hab hp hp0 hx
  have hmass_eq : (∫ x in a..b, |E x| / p x) =
      (∫ x in a..b, |W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x| / p x) :=
    intervalIntegral.integral_congr (fun x hx => congrArg (fun z => |z| / p x)
      (hEeq x (by simpa only [uIcc_of_le hab.le] using hx)))
  have hmass' : (∫ x in a..b, |E x| / p x) ≤ δ := hmass_eq.trans_le hmass
  have hV : ContinuousOn (fun x => p x ^ 2 + W x) (Icc a b) := (hp.continuousOn.pow 2).add hW
  have hcoefficient : ∀ x ∈ Icc a b,
      p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x + E x =
          p x ^ 2 + W x := fun x hx => by linarith [hEeq x hx]
  obtain ⟨w_d, hwd, _, hwdB, hwdpB, hwdb, hwdpb, hdcorr⟩ :=
    GiantVortex.FiniteWeberVolterra.exists_terminal_correction
      hab (hp.of_le (by norm_num)) hE hp0 hδ hsmall hmass'
  obtain ⟨w_g, hwg, _, hwgB, hwgpB, hwga, hwgpa, hgcorr⟩ :=
    GiantVortex.FiniteWeberVolterra.exists_initial_correction
      hab (hp.of_le (by norm_num)) hE hp0 hδ hsmall hmass'
  have hdcorr' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin w_d (Icc a b)) (Icc a b) x = E x * (1 + w_d x) +
        (-2 * (-1) * p x + derivWithin p (Icc a b) x / p x) * derivWithin w_d (Icc a b) x := by
    simpa only [mul_neg_one, neg_neg] using hdcorr
  have hgcorr' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin w_g (Icc a b)) (Icc a b) x = E x * (1 + w_g x) +
        (-2 * 1 * p x + derivWithin p (Icc a b) x / p x) * derivWithin w_g (Icc a b) x := by
    simpa only [mul_one] using hgcorr
  have hdODE := GiantVortex.FiniteWeberCorrection.corrected_model_ode
    p w_d E (-1) 1 hab hp hp0 hwd (by norm_num) hdcorr'
  have hgODE := GiantVortex.FiniteWeberCorrection.corrected_model_ode
    p w_g E 1 (1 / 2) hab hp hp0 hwg (by norm_num) hgcorr'
  have hdODE' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin (fun t => model p a (-1) 1 t * (1 + w_d t)) (Icc a b))
        (Icc a b) x = (p x ^ 2 + W x) * (model p a (-1) 1 x * (1 + w_d x)) :=
    fun x hx => (hdODE x hx).trans
      (congrArg (fun q => q * (model p a (-1) 1 x * (1 + w_d x))) (hcoefficient x hx))
  have hgODE' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin (fun t => model p a 1 (1 / 2) t * (1 + w_g t)) (Icc a b))
        (Icc a b) x = (p x ^ 2 + W x) * (model p a 1 (1 / 2) x * (1 + w_g x)) :=
    fun x hx => (hgODE x hx).trans
      (congrArg (fun q => q * (model p a 1 (1 / 2) x * (1 + w_g x))) (hcoefficient x hx))
  exact exists_frame_of_corrected_solutions p (fun x => p x ^ 2 + W x) w_d w_g
    hab hp hp0 hV hδ hsmall hpp hwd hwg
    (fun x hx => ⟨hwdB x hx, hwdpB x hx⟩) (fun x hx => ⟨hwgB x hx, hwgpB x hx⟩)
    ⟨hwdb, hwdpb⟩ ⟨hwga, hwgpa⟩ hdODE' hgODE'

end GiantVortex.FiniteWeber
end
