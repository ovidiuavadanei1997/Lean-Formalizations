module

public import GiantVortex.IntervalScalarMultiply
public import GiantVortex.IntervalH2ACJets
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The Leibniz jet belongs to the full weak H² graph. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {a b : ℝ}

/-- The three literal Leibniz components of a scalar product. -/
def productJet (hab : a < b) (u v : IntervalH2 ℝ a b) : Jet ℝ a b :=
  WithLp.toLp 2 ![
    scalarMultiply hab (representative hab 0 u) (component 0 v),
    scalarMultiply hab (representative hab 1 u) (component 0 v) +
      scalarMultiply hab (representative hab 0 u) (component 1 v),
    scalarMultiply hab (representative hab 0 v) (component 2 u) +
      (2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v) +
      scalarMultiply hab (representative hab 0 u) (component 2 v)]

/-- Replacing a canonical coefficient by any AC version does not change its product. -/
theorem scalarMultiply_ae_of_ac (hab : a < b) (i : Fin 2) (u : IntervalH2 ℝ a b)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (heq : component i.castSucc u =ᵐ[volume.restrict (Icc a b)] f)
    (g : Lp ℝ 2 (volume.restrict (Icc a b))) :
    scalarMultiply hab (representative hab i u) g =ᵐ[volume.restrict (Icc a b)]
      fun x => f x * g x := by
  filter_upwards [coeFn_scalarMultiply hab (representative hab i u) g,
    ae_restrict_mem measurableSet_Icc] with x hx hm
  rw [hx, show extend hab (representative hab i u) x = f x from
    (extend_apply hab _ ⟨x, hm⟩).trans (representative_eq_of_ac hab i u hf heq ⟨x, hm⟩)]

/-- Both weak derivative identities hold for arbitrary H² factors. -/
theorem productJet_weak_identity (hab : a < b) (u v : IntervalH2 ℝ a b)
    (i : Fin 2) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t in Icc a b, φ t • productJet hab u v i.succ t) =
      -(∫ t in Icc a b, deriv φ t • productJet hab u v i.castSucc t) := by
  obtain ⟨f, f', hf, hf', hef, hef', _hdf, hdf, hdf', _hf2, _hf'2⟩ :=
    exists_c1_representative_of_two_weak_derivatives hab
      (Lp.memLp (component 0 u)) (Lp.memLp (component 1 u)) (Lp.memLp (component 2 u))
      (weak_identity u 0) (weak_identity u 1)
  obtain ⟨g, g', hg, hg', heg, heg', _hdg, hdg, hdg', _hg2, _hg'2⟩ :=
    exists_c1_representative_of_two_weak_derivatives hab
      (Lp.memLp (component 0 v)) (Lp.memLp (component 1 v)) (Lp.memLp (component 2 v))
      (weak_identity v 0) (weak_identity v 1)
  have he0 : productJet hab u v 0 =ᵐ[volume.restrict (Icc a b)] fun x => f x * g x := by
    filter_upwards [scalarMultiply_ae_of_ac hab 0 u hf hef (component 0 v), heg] with x hx hy
    exact hx.trans (congrArg (f x * ·) hy)
  have he1 : productJet hab u v 1 =ᵐ[volume.restrict (Icc a b)]
      fun x => f' x * g x + f x * g' x := by
    filter_upwards [Lp.coeFn_add
        (scalarMultiply hab (representative hab 1 u) (component 0 v))
        (scalarMultiply hab (representative hab 0 u) (component 1 v)),
      scalarMultiply_ae_of_ac hab 1 u hf' hef' (component 0 v),
      scalarMultiply_ae_of_ac hab 0 u hf hef (component 1 v), heg, heg'] with x hx h1 h0 h2 h3
    exact hx.trans (by simp only [Pi.add_apply, h1, h0, h2, h3])
  have he2 : productJet hab u v 2 =ᵐ[volume.restrict (Icc a b)]
      fun x => g x * component 2 u x + 2 * (f' x * g' x) + f x * component 2 v x := by
    filter_upwards [Lp.coeFn_add
        (scalarMultiply hab (representative hab 0 v) (component 2 u) +
          (2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v))
        (scalarMultiply hab (representative hab 0 u) (component 2 v)),
      Lp.coeFn_add (scalarMultiply hab (representative hab 0 v) (component 2 u))
        ((2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v)),
      Lp.coeFn_smul (2 : ℝ) (scalarMultiply hab (representative hab 1 u) (component 1 v)),
      scalarMultiply_ae_of_ac hab 0 v hg heg (component 2 u),
      scalarMultiply_ae_of_ac hab 1 u hf' hef' (component 1 v),
      scalarMultiply_ae_of_ac hab 0 u hf hef (component 2 v), heg'] with x h0 h1 h2 h3 h4 h5 h6
    exact h0.trans (by simp only [Pi.add_apply, h1, h2, Pi.smul_apply, smul_eq_mul,
      h3, h4, h5, h6])
  fin_cases i
  · apply weak_identity_of_ac hab _ _ (hf.fun_mul hg) he0
    · filter_upwards [hdf, hdg, (ae_restrict_iff' measurableSet_Icc).mp he1] with x hx hy he
      intro hm
      change HasDerivAt (fun t => f t * g t) (productJet hab u v 1 x) x
      rw [he ((uIcc_of_le hab.le) ▸ hm)]
      exact (hx hm).mul (hy hm)
    · exact hφ
    · exact hs
  · apply weak_identity_of_ac hab _ _ ((hf'.fun_mul hg).add (hf.fun_mul hg')) he1
    · filter_upwards [hdf, hdg, hdf', hdg', (ae_restrict_iff' measurableSet_Icc).mp he2]
        with x h0 h1 h2 h3 he
      intro hm
      change HasDerivAt (fun t => f' t * g t + f t * g' t) (productJet hab u v 2 x) x
      rw [he ((uIcc_of_le hab.le) ▸ hm)]
      convert ((h2 hm).mul (h1 hm)).add ((h0 hm).mul (h3 hm)) using 1
      ring
    · exact hφ
    · exact hs

end GiantVortex.IntervalH2Analysis
end
