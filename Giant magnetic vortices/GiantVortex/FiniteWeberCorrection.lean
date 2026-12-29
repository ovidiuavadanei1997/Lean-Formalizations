module

public import GiantVortex.FiniteWeberModelEquation
public import GiantVortex.FiniteWeberCorrectionCalculus
public import GiantVortex.FiniteWeberCorrectionAlgebra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reconstructing the true scalar ODE from a literal multiplicative model correction. -/

public section
open Set
open GiantVortex.FiniteWeber
namespace GiantVortex.FiniteWeberCorrection

/-- A C² correction preserves the model's finite-interval C² regularity. -/
theorem contDiffOn_corrected_model {a b : ℝ} (p w : ℝ → ℝ) (σ c : ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hw : ContDiffOn ℝ 2 w (Icc a b)) :
    ContDiffOn ℝ 2 (fun x => model p a σ c x * (1 + w x)) (Icc a b) := by
  exact (contDiffOn_model p σ c hab hp hp0).mul (contDiffOn_const.add hw)

/-- The explicit first jet of the corrected model, using genuine within derivatives. -/
theorem derivWithin_corrected_model {a b x : ℝ} (p w : ℝ → ℝ) (σ c : ℝ)
    (hab : a < b) (hp : DifferentiableOn ℝ p (Icc a b))
    (hw : DifferentiableOn ℝ w (Icc a b)) (hx : x ∈ Icc a b) (hp0 : 0 < p x) :
    derivWithin (fun y => model p a σ c y * (1 + w y)) (Icc a b) x =
      (σ * p x - derivWithin p (Icc a b) x / (2 * p x)) *
        model p a σ c x * (1 + w x) + model p a σ c x * derivWithin w (Icc a b) x := by
  exact ((hasDerivWithinAt_model p σ c hp.continuousOn hx hp0
    (hp x hx).hasDerivWithinAt).mul ((hw x hx).hasDerivWithinAt.const_add 1)).derivWithin
      (uniqueDiffOn_Icc hab x hx)

/-- The model and correction equations combine into the true scalar ODE. -/
theorem corrected_model_ode {a b : ℝ} (p w E : ℝ → ℝ) (σ c : ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hw : ContDiffOn ℝ 2 w (Icc a b))
    (hσ : σ ^ 2 = 1)
    (hω : ∀ x ∈ Icc a b, derivWithin (derivWithin w (Icc a b)) (Icc a b) x =
      E x * (1 + w x) + (-2 * σ * p x + derivWithin p (Icc a b) x / p x) *
        derivWithin w (Icc a b) x) :
    ∀ x ∈ Icc a b,
      derivWithin (derivWithin (fun y => model p a σ c y * (1 + w y)) (Icc a b))
        (Icc a b) x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x + E x) *
          (model p a σ c x * (1 + w x)) := by
  intro x hx
  rw [second_derivWithin_mul_one_add (uniqueDiffOn_Icc hab)
    (contDiffOn_model p σ c hab hp hp0) hw hx,
    derivWithin_model_jet p σ c hab hp hp0 hx, hσ, one_mul,
    derivWithin_model p σ c hab (hp.differentiableOn (by norm_num)) hx (hp0 x hx), hω x hx]
  exact correction_transport_cancellation σ (p x) (derivWithin p (Icc a b) x)
    (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x)
    (E x) (model p a σ c x) (w x) (derivWithin w (Icc a b) x) (hp0 x hx).ne'

/-- Zero terminal correction jets preserve the model's exact terminal data. -/
theorem corrected_model_terminal_jets {a b : ℝ} (p w : ℝ → ℝ) (σ c : ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hw : ContDiffOn ℝ 2 w (Icc a b))
    (hwb : w b = 0) (hwpb : derivWithin w (Icc a b) b = 0) :
    model p a σ c b * (1 + w b) = model p a σ c b ∧
      derivWithin (fun y => model p a σ c y * (1 + w y)) (Icc a b) b =
        derivWithin (model p a σ c) (Icc a b) b := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hMd : DifferentiableOn ℝ (model p a σ c) (Icc a b) :=
    (contDiffOn_model p σ c hab hp hp0).differentiableOn (by norm_num)
  have hwd : DifferentiableOn ℝ w (Icc a b) := hw.differentiableOn (by norm_num)
  rw [derivWithin_mul_one_add (hMd b hb) (hwd b hb), hwb, hwpb]
  simp only [add_zero, mul_one, mul_zero, and_self]

/-- A zero initial correction velocity preserves the exact model Robin relation. -/
theorem corrected_model_initial_robin {a b : ℝ} (p w : ℝ → ℝ) (σ c : ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hw : ContDiffOn ℝ 2 w (Icc a b))
    (hwpa : derivWithin w (Icc a b) a = 0) :
    derivWithin (fun y => model p a σ c y * (1 + w y)) (Icc a b) a * model p a σ c a =
      (model p a σ c a * (1 + w a)) * derivWithin (model p a σ c) (Icc a b) a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hMd : DifferentiableOn ℝ (model p a σ c) (Icc a b) :=
    (contDiffOn_model p σ c hab hp hp0).differentiableOn (by norm_num)
  have hwd : DifferentiableOn ℝ w (Icc a b) := hw.differentiableOn (by norm_num)
  rw [derivWithin_mul_one_add (hMd a ha) (hwd a ha), hwpa]
  ring

end GiantVortex.FiniteWeberCorrection
end
