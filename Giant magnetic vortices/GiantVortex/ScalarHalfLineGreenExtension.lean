module

public import GiantVortex.IntervalC1RayGluing
public import GiantVortex.ScalarMixedGreenCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extend the literal finite mixed Green response by the matching decaying solution.
The forcing is retained at T; its second-order equation is asserted separately on each side. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ScalarHalfLineGreenExtension
open ScalarMixedGreenCalculus

/-- The mixed endpoint condition identifies the first jet of the decaying continuation. -/
theorem endpoint_jet_match {d dp ell ellp F : ℝ → ℝ} {K T : ℝ}
    (hne : d T ≠ 0) :
    responseJet d dp ell ellp F K T T =
      (response d ell F K T T / d T) * dp T := by
  simpa only [response, responseJet, intervalIntegral.integral_same, mul_zero, sub_zero] using
      (show -dp T * (∫ s in K..T, ell s * F s) =
        (-d T * (∫ s in K..T, ell s * F s) / d T) * dp T from by field_simp [hne])

/-- The finite split response extends by its matching decaying tail to the full ray.
No second derivative at the cutoff and no terminal vanishing of the forcing is required. -/
theorem exists_extension {K T : ℝ} (hKT : K ≤ T) {V d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hell : ∀ x ∈ Icc K T, HasDerivWithinAt ell (ellp x) (Icc K T) x)
    (hellp : ∀ x ∈ Icc K T, HasDerivWithinAt ellp (V x * ell x) (Icc K T) x)
    (hW : ∀ x ∈ Icc K T, ell x * dp x - ellp x * d x = -1)
    (hF : ContinuousOn F (Icc K T)) (hellK : ell K = 0) (hne : d T ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 0)) :
    ∃ v vp : ℝ → ℝ,
      ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
      (∀ x ∈ Icc K T, v x = response d ell F K T x ∧
        vp x = responseJet d dp ell ellp F K T x) ∧
      (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
      (∀ x ∈ Ico K T, HasDerivWithinAt vp (V x * v x + F x) (Ico K T) x) ∧
      (∀ x ∈ Ioi T, HasDerivWithinAt vp (V x * v x) (Ioi T) x) ∧
      v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ x ∈ Ici T, v x = (response d ell F K T T / d T) * d x ∧
        vp x = (response d ell F K T T / d T) * dp x) :=
  let f := response d ell F K T
  let fp := responseJet d dp ell ellp F K T
  let a := f T / d T
  let v := fun x => if x ≤ T then f x else a * d x
  let vp := fun x => if x ≤ T then fp x else a * dp x
  have hdf : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x :=
    fun x hx => (hd x hx.1).mono (fun _ hy => hy.1)
  have hdpf : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x :=
    fun x hx => (hdp x hx.1).mono (fun _ hy => hy.1)
  have hf : ∀ x ∈ Icc K T, HasDerivWithinAt f (fp x) (Icc K T) x :=
    fun x hx => hasDerivWithinAt_response hdf hell hF hx
  have hfp : ∀ x ∈ Icc K T,
      HasDerivWithinAt fp (V x * f x + F x) (Icc K T) x :=
    fun x hx => hasDerivWithinAt_responseJet hdf hdpf hell hellp hW hF hx
  have hg : ∀ x ∈ Ici T, HasDerivWithinAt (fun y => a * d y) (a * dp x) (Ici T) x :=
    fun x hx => ((hd x (hKT.trans hx)).const_mul a).mono (fun _ hy => hKT.trans hy)
  have hmatch : f T = a * d T := (div_mul_cancel₀ (f T) hne).symm
  have hmatchp : fp T = a * dp T := endpoint_jet_match hne
  have hv : ∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x :=
    fun x hx => IntervalC1RayGluing.hasDerivWithinAt_ite_le hKT hf hg hmatch hmatchp hx
  have hvpc : ContinuousOn vp (Ici K) :=
    IntervalC1RayGluing.continuousOn_ite_le hKT
      (fun x hx => (hfp x hx).continuousWithinAt)
      ((show ContinuousOn dp (Ici T) from
        fun x hx => ((hdp x (hKT.trans hx)).continuousWithinAt).mono
          (fun _ hy => hKT.trans hy)).const_mul a) hmatchp
  have hbefore : ∀ x ∈ Ico K T,
      HasDerivWithinAt vp (V x * v x + F x) (Ico K T) x :=
    fun x hx => (((hfp x ⟨hx.1, hx.2.le⟩).mono Ico_subset_Icc_self).congr_of_mem
      (fun y hy => ite_eq_left hy.2.le) hx).congr_deriv
        (congrArg (fun z => V x * z + F x) (ite_eq_left hx.2.le).symm)
  have hafter : ∀ x ∈ Ioi T, HasDerivWithinAt vp (V x * v x) (Ioi T) x :=
    fun x hx => ((((hdp x (hKT.trans hx.le)).const_mul a).mono
      (fun _ hy => hKT.trans (le_of_lt hy))).congr_of_mem
        (fun y hy => ite_eq_right (not_le.mpr hy)) hx).congr_deriv
          ((mul_left_comm a (V x) (d x)).trans
            (congrArg (fun z => V x * z) (ite_eq_right (not_le.mpr hx)).symm))
  have htail : ∀ x ∈ Ici T, v x = a * d x ∧ vp x = a * dp x :=
    fun x hx => ⟨IntervalC1RayGluing.ite_le_eq_right (f := f) (g := fun y => a * d y) hmatch hx,
      IntervalC1RayGluing.ite_le_eq_right (f := fp) (g := fun y => a * dp y) hmatchp hx⟩
  have hvlim : Tendsto v atTop (𝓝 0) :=
    (show Tendsto (fun x => a * d x) atTop (𝓝 0) from
      by simpa only [mul_zero] using hdlim.const_mul a).congr'
        ((eventually_ge_atTop T).mono (fun x hx => (htail x hx).1.symm))
  ⟨v, vp, (fun x hx => (hv x hx).continuousWithinAt), hvpc,
    (fun _ hx => ⟨ite_eq_left hx.2, ite_eq_left hx.2⟩), hv, hbefore, hafter,
    (ite_eq_left hKT).trans (response_left hellK), hvlim, htail⟩

end GiantVortex.ScalarHalfLineGreenExtension
end
