module

public import GiantVortex.TerminalWKBVolterra

/-! Literal reflection of a bounded continuous correction to the negative ray. -/

public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.TerminalWKB

@[expose] noncomputable def reflectedBCF {L : ℝ} (v : Ici L →ᵇ ℝ) : Iic (-L) →ᵇ ℝ :=
  v.compContinuous ⟨fun y => projIci L (-(y : ℝ)),
    (continuous_const.max continuous_subtype_val.neg).subtype_mk
      (fun y => le_max_left L (-(y : ℝ)))⟩

theorem reflectedBCF_apply {L : ℝ} (v : Ici L →ᵇ ℝ) (y : Iic (-L)) :
    reflectedBCF v y = v (projIci L (-(y : ℝ))) := rfl

theorem extend_reflectedBCF {L : ℝ} (v : Ici L →ᵇ ℝ) {s : ℝ} (hs : L ≤ s) :
    PrivateVolterraOperator.extend (-L) (reflectedBCF v) (-s) = v (projIci L s) := by
  simp only [PrivateVolterraOperator.extend, min_eq_left (neg_le_neg hs), reflectedBCF_apply, neg_neg]

end GiantVortex.TerminalWKB
end
