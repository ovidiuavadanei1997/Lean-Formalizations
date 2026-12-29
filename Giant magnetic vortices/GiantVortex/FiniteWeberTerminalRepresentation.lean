module

public import GiantVortex.FiniteWeberFrameUniqueness
public import GiantVortex.FiniteWeberVolterraCorrections
public import GiantVortex.FiniteWeberCorrection
public import GiantVortex.FiniteWeberDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The terminal Volterra equation for an arbitrary intrinsic finite frame.
The correction is constructed, then identified by its actual terminal jets. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberCorrection
namespace GiantVortex.FiniteWeberVolterra

theorem exists_correction_of_terminal_frame {a b δ : ℝ} (p W d g : ℝ → ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hW : ContinuousOn W (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * d x)
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * g x)
    (hWr : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1)
    (hdb : d b = model p a (-1) 1 b)
    (hdpb : derivWithin d (Icc a b) b = derivWithin (model p a (-1) 1) (Icc a b) b)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hmass : (∫ x in a..b, |W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x| / p x) ≤ δ) :
    let E := fun x => W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x
    ∃ ω : ℝ → ℝ, ContDiffOn ℝ 2 ω (Icc a b) ∧
      (∀ x ∈ Icc a b, d x = model p a (-1) 1 x * (1 + ω x)) ∧
      (∀ x ∈ Icc a b, ω x = terminalValue p E (fun s => 1 + ω s) a b x) ∧
      (∀ x ∈ Icc a b, derivWithin ω (Icc a b) x =
        terminalSlope p E (fun s => 1 + ω s) a b x) ∧
      (∀ x ∈ Icc a b, |ω x| ≤ δ) ∧
      (∀ x ∈ Icc a b, |derivWithin ω (Icc a b) x| / p x ≤ 2 * δ) := by
  dsimp only
  let E := fun x => W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x
  have hE : ContinuousOn E (Icc a b) :=
    (continuousOn_amplitude_defect p W hab hp hp0 hW).congr
      (fun x hx => (amplitude_defect_eq p W hab hp hp0 hx).symm)
  obtain ⟨ω, hω, hωint, hωB, hωpB, hωb, hωpb, hωODE⟩ :=
    exists_terminal_correction hab (hp.of_le (by norm_num)) hE hp0 hδ hsmall hmass
  have hωODE' : ∀ x ∈ Icc a b,
      derivWithin (derivWithin ω (Icc a b)) (Icc a b) x = E x * (1 + ω x) +
        (-2 * (-1) * p x + derivWithin p (Icc a b) x / p x) * derivWithin ω (Icc a b) x := by
    simpa only [mul_neg_one, neg_neg] using hωODE
  let H := fun x => model p a (-1) 1 x * (1 + ω x)
  have hH : ContDiffOn ℝ 2 H (Icc a b) :=
    contDiffOn_corrected_model p ω (-1) 1 hab hp hp0 hω
  have hHODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin H (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * H x := by
    intro x hx
    have he := corrected_model_ode p ω E (-1) 1 hab hp hp0 hω (by norm_num) hωODE' x hx
    have hc : p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x + E x =
          p x ^ 2 + W x := by dsimp only [E]; ring
    exact he.trans (congrArg (fun q => q * H x) hc)
  have hterminal := corrected_model_terminal_jets p ω (-1) 1 hab hp hp0 hω hωb hωpb
  have hdH : EqOn d H (Icc a b) :=
    FiniteWeberBasis.eqOn_of_same_jets hab ⟨hab.le, le_rfl⟩
      (fun x => p x ^ 2 + W x) d g d H ((hp.continuousOn.pow 2).add hW)
      hd hg hd hH hdODE hgODE hdODE hHODE hWr
      (hdb.trans hterminal.1.symm) (hdpb.trans hterminal.2.symm)
  have hF : ContinuousOn (fun x => 1 + ω x) (Icc a b) :=
    continuousOn_const.add hω.continuousOn
  have hfix : ∀ x ∈ Icc a b, ω x = terminalValue p E (fun s => 1 + ω s) a b x :=
    fun x hx => (hωint x hx).trans
      (terminalValue_eq_model_integral hp.continuousOn hE hF hp0 hx).symm
  refine ⟨ω, hω, hdH, hfix, ?_, hωB, hωpB⟩
  intro x hx
  exact ((hasDerivWithinAt_terminalValue hp.continuousOn hE hF hp0 hx).congr_of_mem
    hfix hx).derivWithin (uniqueDiffOn_Icc hab x hx)

end GiantVortex.FiniteWeberVolterra
end
