module

public import GiantVortex.ScalarReductionOfOrder

/-! Reduction of order and primitives on the closed infinite ray. -/

public section
open Set MeasureTheory Filter
namespace GiantVortex.ScalarHalfLine

theorem hasDerivWithinAt_ray_of_local {K x v : ℝ} {f : ℝ → ℝ}
    (h : HasDerivWithinAt f v (Icc K (x + 1)) x) :
    HasDerivWithinAt f v (Ici K) x :=
  h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one x))))

theorem primitive_hasDerivWithinAt {K x : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici K)) (hx : K ≤ x) :
    HasDerivWithinAt (fun y => ∫ s in K..y, f s) (f x) (Ici K) x :=
  hasDerivWithinAt_ray_of_local (FiniteWeberVolterra.primitive_hasDerivWithinAt_right
    (hc.mono (fun _ hy => hy.1)) ⟨hx, le_add_of_nonneg_right zero_le_one⟩)

theorem companion_jets {K : ℝ} {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hne : ∀ x ∈ Ici K, d x ≠ 0) :
    ∀ x ∈ Ici K,
      HasDerivWithinAt (ScalarReductionOfOrder.companion d K)
        (ScalarReductionOfOrder.companionJet d dp K x) (Ici K) x ∧
      HasDerivWithinAt (ScalarReductionOfOrder.companionJet d dp K)
        (V x * ScalarReductionOfOrder.companion d K x) (Ici K) x := by
  exact fun x hx => ⟨hasDerivWithinAt_ray_of_local
    (ScalarReductionOfOrder.hasDerivWithinAt_companion
      (fun y hy => (hd y hy.1).mono (fun _ hz => hz.1)) (fun y hy => hne y hy.1)
      ⟨hx, le_add_of_nonneg_right zero_le_one⟩),
    hasDerivWithinAt_ray_of_local (ScalarReductionOfOrder.hasDerivWithinAt_companionJet
      (fun y hy => (hd y hy.1).mono (fun _ hz => hz.1))
      (fun y hy => (hdp y hy.1).mono (fun _ hz => hz.1)) (fun y hy => hne y hy.1)
      ⟨hx, le_add_of_nonneg_right zero_le_one⟩)⟩

end GiantVortex.ScalarHalfLine
end
