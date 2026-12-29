module

public import GiantVortex.InterfaceJacobiPotential
public import GiantVortex.IntervalPotentialOperator
public import GiantVortex.Frozen.IntervalH2RepresentativeExistenceV1

/-! Exact identities between the literal public norm/trace expressions and the analytical operator API. -/

noncomputable section
public section
open MeasureTheory Set
namespace GiantVortex.InterfaceWindow
open IntervalH2Analysis InterfacePotential
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- The analytical operator represents the literal differential residual almost everywhere. -/
theorem coeFn_windowOperator (hab : a < b) (β : Ioo (0 : ℝ) 4) (u : IntervalH2 E a b) :
    secondOrderOperator hab (window β a b) u =ᵐ[volume.restrict (Icc a b)]
      fun y => u.val 2 y - interfaceJacobiPotential β y (u.val 0 y) := by
  filter_upwards [Lp.coeFn_sub (component 2 u) (potentialMultiply hab (window β a b) (component 0 u)),
    coeFn_potentialMultiply hab (window β a b) (component 0 u),
    ae_restrict_mem measurableSet_Icc] with y hs hp hy
  change (component 2 u - potentialMultiply hab (window β a b) (component 0 u)) y = _
  rw [hs, Pi.sub_apply, hp, show extend hab (window β a b) y = interfaceJacobiPotential β y from
    extend_apply hab (window β a b) ⟨y, hy⟩]
  rfl

/-- The literal residual is genuinely square integrable for every full H² element. -/
theorem memLp_literal_residual (hab : a < b) (β : Ioo (0 : ℝ) 4) (u : IntervalH2 E a b) :
    MemLp (fun y => u.val 2 y - interfaceJacobiPotential β y (u.val 0 y)) 2
      (volume.restrict (Icc a b)) :=
  (memLp_congr_ae (coeFn_windowOperator hab β u)).mp (Lp.memLp _)

/-- Measurability of the literal expression is inherited from its actual L² representative. -/
theorem aestronglyMeasurable_literal_residual (hab : a < b) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E a b) :
    AEStronglyMeasurable (fun y => u.val 2 y - interfaceJacobiPotential β y (u.val 0 y))
      (volume.restrict (Icc a b)) :=
  (Lp.aestronglyMeasurable (secondOrderOperator hab (window β a b) u)).congr
    (coeFn_windowOperator hab β u)

/-- The literal sqrt-integral in the public statement is exactly the L² residual norm. -/
theorem sqrt_integral_literal_residual (hab : a < b) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E a b) :
    Real.sqrt (∫ y in Icc a b, ‖u.val 2 y - interfaceJacobiPotential β y (u.val 0 y)‖ ^ 2) =
      ‖secondOrderOperator hab (window β a b) u‖ := by
  have hi := integral_congr_ae ((coeFn_windowOperator hab β u).symm.fun_comp (fun z : E => ‖z‖ ^ 2))
  simp only [Function.comp_def] at hi
  rw [hi]
  exact sqrt_integral_norm_sq _

/-- The full H² norm is the literal ambient three-component L² norm. -/
theorem norm_eq_ambient (u : IntervalH2 E a b) : ‖u‖ = ‖u.val‖ := rfl

/-- The exact choice used by the public statement is the canonical analytical representative. -/
theorem frozen_representative_eq (hab : a < b) (u : IntervalH2 E a b) (i : Fin 2) :
    (intervalH2_existsUnique_representative hab u i).exists.choose = representative hab i u :=
  (representative_iff hab i u _).mpr (intervalH2_existsUnique_representative hab u i).exists.choose_spec

end GiantVortex.InterfaceWindow
end
