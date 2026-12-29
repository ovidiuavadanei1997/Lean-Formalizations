module

public import GiantVortex.IntervalJetCompleteness
public import GiantVortex.IntervalWeightedNormAlgebra
public import GiantVortex.SumNormBallContraction

/-! Banach's theorem in the exact weighted sum norm of intrinsic interval jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem existsUnique_weighted_ball_fixedPoint {a b : ℝ} (hab : a ≤ b)
    (w0 w1 : C(Icc a b, ℝ)) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (P : Jet a b × Jet a b → Jet a b × Jet a b)
    (hball : ∀ z, jetNorm w0 w1 h0 h1 z.1 + jetNorm w0 w1 h0 h1 z.2 ≤ r →
      jetNorm w0 w1 h0 h1 (P z).1 + jetNorm w0 w1 h0 h1 (P z).2 ≤ r)
    (hLip : ∀ z u,
      jetNorm w0 w1 h0 h1 z.1 + jetNorm w0 w1 h0 h1 z.2 ≤ r →
      jetNorm w0 w1 h0 h1 u.1 + jetNorm w0 w1 h0 h1 u.2 ≤ r →
      jetNorm w0 w1 h0 h1 ((P z).1-(P u).1) +
        jetNorm w0 w1 h0 h1 ((P z).2-(P u).2) ≤
      (1/3:ℝ)*(jetNorm w0 w1 h0 h1 (z.1-u.1)+jetNorm w0 w1 h0 h1 (z.2-u.2))) :
    ∃! z : Jet a b × Jet a b,
      jetNorm w0 w1 h0 h1 z.1 + jetNorm w0 w1 h0 h1 z.2 ≤ r ∧ P z = z := by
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
  let ep := e.prodCongr e
  let f : Q.range × Q.range → Q.range × Q.range := fun z => ep (P (ep.symm z))
  have hsum : ∀ z, ‖(ep z).1‖+‖(ep z).2‖ =
      jetNorm w0 w1 h0 h1 z.1+jetNorm w0 w1 h0 h1 z.2 :=
    fun z => congrArg₂ (fun x y:ℝ => x+y) (hnorm z.1) (hnorm z.2)
  have hsum_inv : ∀ z : Q.range × Q.range,
      jetNorm w0 w1 h0 h1 (ep.symm z).1+jetNorm w0 w1 h0 h1 (ep.symm z).2 =
        ‖z.1‖+‖z.2‖ := fun z => (hsum (ep.symm z)).symm.trans
          (congrArg (fun u : Q.range × Q.range => ‖u.1‖+‖u.2‖) (ep.apply_symm_apply z))
  have hfball : ∀ z, ‖z.1‖+‖z.2‖ ≤ r → ‖(f z).1‖+‖(f z).2‖ ≤ r :=
    fun z hz => (hsum (P (ep.symm z))).trans_le (hball _ ((hsum_inv z).trans_le hz))
  have hfLip : ∀ z u, ‖z.1‖+‖z.2‖ ≤ r → ‖u.1‖+‖u.2‖ ≤ r →
      ‖(f z).1-(f u).1‖+‖(f z).2-(f u).2‖ ≤ (1/3:ℝ)*(‖z.1-u.1‖+‖z.2-u.2‖) := by
    intro z u hz hu
    change ‖(ep (P (ep.symm z))-ep (P (ep.symm u))).1‖+
      ‖(ep (P (ep.symm z))-ep (P (ep.symm u))).2‖ ≤ _
    rw [← map_sub ep, hsum]
    exact (hLip _ _ ((hsum_inv z).trans_le hz) ((hsum_inv u).trans_le hu)).trans_eq
      (congrArg ((1/3:ℝ)*·) (by simpa only [map_sub, Prod.fst_sub, Prod.snd_sub] using hsum_inv (z-u)))
  obtain ⟨z, hz, huniq⟩ := existsUnique_sum_ball_fixedPoint hr f hfball hfLip
  refine ⟨ep.symm z, ⟨(hsum_inv z).trans_le hz.1, ?_⟩, fun u hu => ?_⟩
  · exact ep.injective (hz.2.trans (ep.apply_symm_apply z).symm)
  · apply ep.injective
    rw [ep.apply_symm_apply]
    apply huniq
    refine ⟨(hsum u).trans_le hu.1, ?_⟩
    exact congrArg ep ((congrArg P (ep.symm_apply_apply u)).trans hu.2)

end GiantVortex.IntervalC1
end
