module

public import GiantVortex.IntervalJetCompleteness
public import GiantVortex.IntervalWeightedNormAlgebra
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The exact weighted jet norm is a Banach norm with the original jet topology. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem exists_weighted_jet_equiv {a b : ℝ} (hab : a ≤ b)
    (w0 w1 : C(Icc a b, ℝ)) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) :
    ∃ S : Submodule ℝ (WithLp 1 (C(Icc a b, ℝ) × C(Icc a b, ℝ))),
      IsClosed (S : Set (WithLp 1 (C(Icc a b, ℝ) × C(Icc a b, ℝ)))) ∧ ∃ e : Jet a b ≃L[ℝ] S,
        ∀ z, ‖e z‖ = jetNorm w0 w1 h0 h1 z := by
  let F := WithLp 1 (C(Icc a b, ℝ) × C(Icc a b, ℝ))
  let Q : Jet a b →ₗ[ℝ] F :=
    { toFun := fun z => WithLp.toLp 1
        (quotient w0 (value z) h0, quotient w1 (velocity z) h1)
      map_add' := fun z u => (WithLp.ext_iff 1).mpr (Prod.ext
        (quotient_add w0 h0 (value z) (value u))
        (quotient_add w1 h1 (velocity z) (velocity u)))
      map_smul' := fun c z => (WithLp.ext_iff 1).mpr (Prod.ext
        (quotient_smul w0 h0 c (value z)) (quotient_smul w1 h1 c (velocity z))) }
  let A : F → Pair a b := fun q => (w0*q.fst, w1*q.snd)
  have hA : Continuous A := (continuous_const.mul (WithLp.continuous_fst 1 _ _)).prodMk
    (continuous_const.mul (WithLp.continuous_snd 1 _ _))
  have hAQ : ∀ z, A (Q z) = z.val := by
    intro z
    apply Prod.ext
    · ext x
      exact mul_div_cancel₀ (value z x) (h0 x)
    · ext x
      exact mul_div_cancel₀ (velocity z x) (h1 x)
  have hinj : Function.Injective Q := fun z u h => Subtype.ext
    ((hAQ z).symm.trans ((congrArg A h).trans (hAQ u)))
  have hrange : (Q.range : Set F) = A ⁻¹' (jetSubmodule a b : Set (Pair a b)) := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      change A (Q z) ∈ jetSubmodule a b
      rw [hAQ]
      exact z.property
    · intro hq
      refine ⟨⟨A q, hq⟩, (WithLp.ext_iff 1).mpr (Prod.ext ?_ ?_)⟩
      · ext x
        exact mul_div_cancel_left₀ (q.fst x) (h0 x)
      · ext x
        exact mul_div_cancel_left₀ (q.snd x) (h1 x)
  have hclosed : IsClosed (Q.range : Set F) := hrange ▸
    (isClosed_jetSubmodule hab).preimage hA
  let : CompleteSpace Q.range := hclosed.completeSpace_coe
  let e := LinearEquiv.ofInjective Q hinj
  have hnorm : ∀ z, ‖e z‖ = jetNorm w0 w1 h0 h1 z := fun z =>
    WithLp.prod_norm_eq_of_L1 (Q z)
  have hquot : ∀ (w : C(Icc a b, ℝ)) (hw : ∀ x, w x ≠ 0),
      Continuous (fun f : C(Icc a b, ℝ) => quotient w f hw) := by
    intro w hw
    have heq : (fun f : C(Icc a b, ℝ) => quotient w f hw) =
        (fun f => f * quotient w 1 hw) := funext (fun f => ContinuousMap.ext
          (fun x => (mul_one_div (f x) (w x)).symm))
    exact heq ▸ continuous_id.mul continuous_const
  have hQ : Continuous Q :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.continuous.comp
      (((hquot w0 h0).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((hquot w1 h1).comp (continuous_snd.comp continuous_subtype_val)))
  have hinv : Continuous e.symm := continuous_induced_rng.mpr
    ((hA.comp continuous_subtype_val).congr (fun q =>
      ((hAQ (e.symm q)).symm.trans
        (congrArg A (congrArg Subtype.val (e.apply_symm_apply q)))).symm))
  exact ⟨Q.range,hclosed,⟨e,hQ.subtype_mk _,hinv⟩,hnorm⟩

end GiantVortex.IntervalC1
end
