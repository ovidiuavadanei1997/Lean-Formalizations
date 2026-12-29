module

public import GiantVortex.ScalarReductionOfOrder
public import GiantVortex.ScalarSquareRootConjugation
public import GiantVortex.IntervalJetCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar endpoint correction from reduction of order, including
the differentiated inverse square-root conjugation. -/

public section
open Set
namespace GiantVortex.ScalarEndpointCorrection

theorem exists_correction_jet {K T R ω : ℝ} {V d dp : ℝ → ℝ}
    (hKT : K < T) (hTR : T < R)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp
      ((V x - 1 / (4 * (R - x) ^ 2)) * d x) (Icc K T) x)
    (hne : ∀ x ∈ Icc K T, d x ≠ 0) :
    ∃ P : IntervalC1.Jet K T,
      (∀ x : Icc K T,
        IntervalC1.value P x = (-ω * ScalarReductionOfOrder.companion d K x) / Real.sqrt (R - x) ∧
        IntervalC1.velocity P x =
          (-ω * ScalarReductionOfOrder.companionJet d dp K x) / Real.sqrt (R - x) +
            (-ω * ScalarReductionOfOrder.companion d K x) /
              (2 * (R - x) * Real.sqrt (R - x))) ∧
      (∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (IntervalC1.velocity P))
        (IntervalC1.velocity P x / (R - x) + V x * IntervalC1.value P x) (Icc K T) (x : ℝ)) ∧
      IntervalC1.value P ⟨K, le_rfl, hKT.le⟩ = 0 ∧
      let t : Icc K T := ⟨T, hKT.le, le_rfl⟩
      (Real.sqrt (R - T) * IntervalC1.value P t) * dp T -
        (Real.sqrt (R - T) * IntervalC1.velocity P t -
          IntervalC1.value P t / (2 * Real.sqrt (R - T))) * d T = ω := by
  let y := fun x => -ω * ScalarReductionOfOrder.companion d K x
  let yp := fun x => -ω * ScalarReductionOfOrder.companionJet d dp K x
  have hy : ∀ x ∈ Icc K T, HasDerivWithinAt y (yp x) (Icc K T) x :=
    fun x hx => (ScalarReductionOfOrder.hasDerivWithinAt_companion hd hne hx).const_mul (-ω)
  have hyp : ∀ x ∈ Icc K T, HasDerivWithinAt yp
      ((V x - 1 / (4 * (R - x) ^ 2)) * y x + Real.sqrt (R - x) * 0) (Icc K T) x :=
    fun x hx => ((ScalarReductionOfOrder.hasDerivWithinAt_companionJet hd hdp hne hx).const_mul
      (-ω)).congr_deriv (by dsimp only [y]; ring)
  let φ := fun x => y x / Real.sqrt (R - x)
  let φp := fun x => yp x / Real.sqrt (R - x) + y x / (2 * (R - x) * Real.sqrt (R - x))
  have hφ : ∀ x ∈ Icc K T, HasDerivWithinAt φ (φp x) (Icc K T) x :=
    fun x hx => ScalarSquareRootConjugation.hasDerivWithinAt_inv_sqrt_mul
      (hx.2.trans_lt hTR) (hy x hx)
  have hφp : ∀ x ∈ Icc K T, HasDerivWithinAt φp
      (φp x / (R - x) + V x * φ x) (Icc K T) x := fun x hx => by
    simpa only [add_zero] using
      ScalarSquareRootConjugation.hasDerivWithinAt_inverse_conjugate_velocity
        (hx.2.trans_lt hTR) (hy x hx) (hyp x hx)
  let P := IntervalC1.ofFunctions φ φp (fun x hx => (hφ x hx).continuousWithinAt)
    (fun x hx => (hφp x hx).continuousWithinAt) hφ
  refine ⟨P, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact fun x => (hφp x x.property).congr_of_mem
      (fun t ht => IccExtend_of_mem hKT.le (IntervalC1.velocity P) ht) x.property
  · change (-ω * ScalarReductionOfOrder.companion d K K) / Real.sqrt (R - K) = 0
    rw [ScalarReductionOfOrder.companion_left, mul_zero, zero_div]
  · change (Real.sqrt (R - T) * φ T) * dp T -
      (Real.sqrt (R - T) * φp T - φ T / (2 * Real.sqrt (R - T))) * d T = ω
    have hs : Real.sqrt (R - T) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hTR)).ne'
    have hv : Real.sqrt (R - T) * φ T = y T := by
      dsimp only [φ]
      field_simp [hs]
    have hp : Real.sqrt (R - T) * φp T - φ T / (2 * Real.sqrt (R - T)) = yp T := by
      have hsq := Real.sq_sqrt (sub_pos.mpr hTR).le
      dsimp only [φ, φp]
      generalize hq : Real.sqrt (R - T) = q at hs hsq ⊢
      rw [← hsq]
      field_simp [hs]
      ring
    rw [hv, hp]
    have hw := congrArg (fun z : ℝ => -ω * z)
      (ScalarReductionOfOrder.companion_wronskian d dp K (hne T ⟨hKT.le, le_rfl⟩))
    convert hw using 1 <;> ring

end GiantVortex.ScalarEndpointCorrection
end
