module

public import GiantVortex.Frozen.HalfLineWeightedJetValueV1
public import GiantVortex.Frozen.HalfLineWeightedJetVelocityV1

/-! Literal access to weighted first jets, with the source sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

/-- Continuous clamping is only a technical ambient representative. -/
@[expose] def extend {a : ℝ} (f : C(Ici a, ℝ)) : C(ℝ, ℝ) :=
  f.comp ⟨fun t => ⟨max a t, le_max_left a t⟩,
    (continuous_const.max continuous_id).subtype_mk _⟩

theorem extend_coe {a : ℝ} (f : C(Ici a, ℝ)) (x : Ici a) :
    extend f (x : ℝ) = f x := by
  exact congrArg f (Subtype.ext (max_eq_right x.property))

theorem exists_representative {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) :
    ∃ f : ℝ → ℝ, (∀ x : Ici a, f x = value z x) ∧
      ∀ x : Ici a, HasDerivWithinAt f (velocity z x) (Ici a) (x : ℝ) := by
  exact z.property

theorem norm_eq {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (z : Jet a w0 w1) :
    ‖z‖ = ‖z.val.fst‖ + ‖z.val.snd‖ := by
  exact WithLp.prod_norm_eq_of_L1 z.val

theorem hasDerivWithinAt_extend_of_mem {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    {z : Pair a} (hz : z ∈ jetSubmodule a w0 w1) (x : Ici a) :
    HasDerivWithinAt (extend (w0 * z.fst.toContinuousMap))
      (w1 x * z.snd x) (Ici a) (x : ℝ) := by
  obtain ⟨f, hf, hfd⟩ := hz
  exact (hfd x).congr_of_mem
    (fun t ht => (extend_coe (w0 * z.fst.toContinuousMap) ⟨t, ht⟩).trans
      (hf ⟨t, ht⟩).symm) x.property

/-- Cache the inherited normed scalar action for the literal sum-norm pair. -/
instance instPairIsBoundedSMul {a : ℝ} {w0 w1 : C(Ici a, ℝ)} :
    IsBoundedSMul ℝ (WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1)))

end GiantVortex.HalfLineC1
end
