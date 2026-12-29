module

public import GiantVortex.IntervalJetCalculus
public import GiantVortex.EmptyCoreHomogeneousEquation

/-! The original chart's ambient derivative representatives give the intrinsic
closed-interval equations used to compare the same chart with the physical pair. -/

public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem chart_equations_of_representatives {K T R N β : ℝ}
    (hKT : K ≤ T) (hTR : T < R) (φ H : Jet K T) (v q : ℝ → ℝ) :
    let G : ℝ → ℝ := fun x => N / (R - x) - N * (R - x) / R ^ 2
    let Gp : ℝ → ℝ := fun x => N / (R - x) ^ 2 + N / R ^ 2
    (∀ x : Icc K T, v x = velocity φ x ∧ q x = Gp x + velocity H x) →
    (∀ x : Icc K T,
      HasDerivWithinAt v
        (velocity φ x / (R - x) + ((G x + value H x) ^ 2 - β) * value φ x +
          β * (value φ x) ^ 3) (Icc K T) (x : ℝ) ∧
      HasDerivWithinAt q
        ((Gp x + velocity H x) / (R - x) + (G x + value H x) / (R - x) ^ 2 +
          2 * (G x + value H x) * (value φ x) ^ 2) (Icc K T) (x : ℝ)) →
    ∀ x : Icc K T,
      HasDerivWithinAt (IccExtend hKT (velocity φ))
        (velocity φ x / (R - x) + ((G x + value H x) ^ 2 - β) * value φ x +
          β * (value φ x) ^ 3) (Icc K T) (x : ℝ) ∧
      HasDerivWithinAt (IccExtend hKT (velocity H))
        (velocity H x / (R - x) + value H x / (R - x) ^ 2 +
          2 * (G x + value H x) * (value φ x) ^ 2) (Icc K T) (x : ℝ) := by
  intro G Gp hrep heq x
  refine ⟨((heq x).1).congr_of_mem (fun y hy =>
    (IccExtend_of_mem hKT (velocity φ) hy).trans (hrep ⟨y, hy⟩).1.symm) x.property, ?_⟩
  have hGp : HasDerivWithinAt Gp (Gp x / (R - x) + G x / (R - x) ^ 2)
      (Icc K T) (x : ℝ) :=
    (EmptyCore.gauge_jet_hasDerivAt N R x
      (sub_pos.mpr (x.property.2.trans_lt hTR)).ne').hasDerivWithinAt
  have hd := ((heq x).2.sub hGp).congr_deriv (show
    ((Gp x + velocity H x) / (R - x) + (G x + value H x) / (R - x) ^ 2 +
      2 * (G x + value H x) * (value φ x) ^ 2) -
      (Gp x / (R - x) + G x / (R - x) ^ 2) =
    velocity H x / (R - x) + value H x / (R - x) ^ 2 +
      2 * (G x + value H x) * (value φ x) ^ 2 from by ring)
  exact hd.congr_of_mem (fun y hy => (IccExtend_of_mem hKT (velocity H) hy).trans
    (by dsimp only [Pi.sub_apply]; rw [(hrep ⟨y, hy⟩).2]; ring)) x.property

end GiantVortex.NonlinearLeft
end
