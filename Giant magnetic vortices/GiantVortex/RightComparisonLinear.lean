module

public import GiantVortex.RightComparisonData
import GiantVortex.PairedHalfLineC2WithinDerivatives
import GiantVortex.SaturatingBesselModeJets
import GiantVortex.SaturatingGreenResponse
import GiantVortex.ExteriorBesselLinearModes
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Saturating comparison of the two linear terms in the right-tail difference.
All derivative coordinates include the closed-ray endpoint. -/

public section
open Set Filter MeasureTheory GiantVortex.PairedHalfLineC2
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem sizeAt_eq_of_values {u : ExteriorC2Space β K} (g h : ℝ → ℝ)
    (hu : ∀ t : Ici (K : ℝ), fieldG u 0 t = g t ∧ fieldH u 0 t = h t)
    (j : Fin 3) (y : Ici (K : ℝ)) :
    sizeAt u j y =
      Real.exp (Real.sqrt 2 * (y : ℝ)) * |iteratedDerivWithin j.val g (Ici (K : ℝ)) y| +
      Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) *
        |iteratedDerivWithin j.val h (Ici (K : ℝ)) y| :=
  have hg : EqOn (HalfLineC1.extend (fieldG u 0)) g (Ici (K : ℝ)) :=
    fun t ht => (HalfLineC1.extend_coe _ ⟨t, ht⟩).trans (hu ⟨t, ht⟩).1
  have hh : EqOn (HalfLineC1.extend (fieldH u 0)) h (Ici (K : ℝ)) :=
    fun t ht => (HalfLineC1.extend_coe _ ⟨t, ht⟩).trans (hu ⟨t, ht⟩).2
  by rw [sizeAt, ← iteratedDerivWithin_fieldG, ← iteratedDerivWithin_fieldH,
    iteratedDerivWithin_congr hg y.property, iteratedDerivWithin_congr hh y.property]

private theorem mode_difference_within {q R : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (ν : Fin 2) (y : Ici (K : ℝ)) (j : Fin 3) :
    let d := fun t => mode (some R) q ν t - mode none q ν t
    iteratedDerivWithin j.val d (Ici (K : ℝ)) y = iteratedDeriv j.val d y :=
  let d := fun t => mode (some R) q ν t - mode none q ν t
  let A := Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R)
  have he (t : ℝ) : HasDerivAt (mode none q ν) (Real.exp (-q * t) * (-q * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-q)).exp
  have hb (t : ℝ) (ht : 0 < R + t) : DifferentiableAt ℝ (mode (some R) q ν) t :=
    (ModifiedBessel.hasDerivAt_scaled_translated_moment hq ht A ν.val).differentiableAt
  have hr (t : ℝ) (ht : t ∈ Ici (K : ℝ)) : 0 < R + t :=
    add_pos (zero_lt_one.trans_le hR) (K.property.trans_le ht)
  have h₁ : EqOn (derivWithin d (Ici (K : ℝ))) (deriv d) (Ici (K : ℝ)) :=
    fun t ht => ((hb t (hr t ht)).fun_sub (he t).differentiableAt).derivWithin
      (uniqueDiffOn_Ici _ t ht)
  have hb' : DifferentiableAt ℝ (deriv (mode (some R) q ν)) (y : ℝ) :=
    (ModifiedBessel.hasDerivAt_deriv_scaled_translated_moment hq (hr y y.property)
      A ν.val).differentiableAt
  have h₂ : DifferentiableAt ℝ (deriv d) (y : ℝ) :=
    (hb'.fun_sub ((he y).mul_const (-q * 1)).differentiableAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (show -R < (y : ℝ) by linarith only [hr y y.property]))
        fun t ht => ((hb t (by linarith only [show -R < t from ht])).hasDerivAt.fun_sub (he t)).deriv)
  match j with
  | 0 => show iteratedDerivWithin 0 d (Ici (K : ℝ)) y = iteratedDeriv 0 d y from
    by rw [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | 1 => show iteratedDerivWithin 1 d (Ici (K : ℝ)) y = iteratedDeriv 1 d y from
    by rw [iteratedDerivWithin_one, iteratedDeriv_one, h₁ y.property]
  | 2 => show iteratedDerivWithin (1 + 1) d (Ici (K : ℝ)) y = iteratedDeriv (1 + 1) d y from
    by rw [iteratedDerivWithin_succ, iteratedDeriv_succ, iteratedDerivWithin_one,
      iteratedDeriv_one, derivWithin_congr h₁ (h₁ y.property),
      h₂.derivWithin (uniqueDiffOn_Ici _ _ y.property)]

private theorem comparison_unscale {q ρ t d A : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hA : 0 ≤ A) (h : |d| ≤ A * Real.exp (-(q + ρ) * t)) :
    Real.exp (q * t) * |d| ≤ A :=
  calc
    _ ≤ Real.exp (q * t) * (A * Real.exp (-(q + ρ) * t)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = A * Real.exp (-ρ * t) := by
      rw [mul_left_comm, ← Real.exp_add, show q * t + -(q + ρ) * t = -ρ * t by ring]
    _ ≤ A := mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) ht.le))

/-- Uniform radial minus planar bounds for amplitudes and for the same
normalized forcing. The rate gap and the cutoff determine one constant. -/
theorem exists_linear_comparison (ρ : ℝ) (hρ : 0 < ρ) (K : Ioi (0 : ℝ)) (hK : 1 ≤ (K : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (R : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ R → 8 ≤ Real.sqrt 2 * R → 8 ≤ Real.sqrt (2 * (β : ℝ)) * R →
      (∀ L L' : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K, basis (some R) L → basis none L' →
        ∀ z j y, sizeAt (L z - L' z) j y ≤ (C * (|z.1| + |z.2|)) * weight R K y) ∧
      (∀ (f : Forcing K) (u v : ExteriorC2Space β K), acts (some R) ρ f u → acts none ρ f v →
        ∀ j y, sizeAt (u - v) j y ≤ (C * ‖f‖) * weight R K y) :=
  let ⟨A, hA, hmode⟩ := ModifiedBessel.exists_uniform_saturating_mode_jets K ρ hK hρ
  let ⟨B, hB, hgreen⟩ := ForwardTailGreen.exists_uniform_saturating_green_jets ρ (ρ / 4)
    hρ (div_pos hρ (by norm_num))
  let C := max A (2 * B)
  ⟨C, hA.trans_le (le_max_left _ _), fun β R hgap hR hmR hμR =>
    have ha := hgap.trans_le (min_le_left _ _)
    have hb := hgap.trans_le (min_le_right _ _)
    have hm : ρ ≤ Real.sqrt 2 := by linarith only [hρ, ha, hb]
    have hμ : ρ ≤ Real.sqrt (2 * (β : ℝ)) := by linarith only [hρ, ha]
    have hm4 : Real.sqrt (2 : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hμ4 : Real.sqrt (2 * (β : ℝ)) ≤ 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
    have hw (y : Ici (K : ℝ)) : 0 ≤ weight R K y :=
      le_min (div_nonneg (by linarith only [show (K : ℝ) ≤ y from y.property])
        (add_nonneg (zero_le_one.trans hR) K.property.le)) zero_le_one
    ⟨fun L L' hL hL' z j y =>
      let d := fun (q : ℝ) (ν : Fin 2) (a t : ℝ) =>
        a * (mode (some R) q ν t - mode none q ν t)
      have hd {q : ℝ} (hq : ρ ≤ q) (hq4 : q ≤ 4) (hx : 8 ≤ q * R)
          (ν : Fin 2) (a : ℝ) :
          Real.exp (q * (y : ℝ)) * |iteratedDerivWithin j.val (d q ν a) (Ici (K : ℝ)) y| ≤
          C * |a| * weight R K y :=
        have h := hmode q hq hq4 R hR ((by norm_num : (2 : ℝ) ≤ 8).trans hx) ν y
          y.property j.val (Nat.le_of_lt_succ j.isLt)
        calc
          _ = |a| * (Real.exp (q * (y : ℝ)) *
              |iteratedDeriv j.val (fun t => mode (some R) q ν t - mode none q ν t) y|) :=
            by rw [iteratedDerivWithin_const_mul_field,
              mode_difference_within (hρ.trans_le hq) hR ν y j, abs_mul, mul_left_comm]
          _ ≤ |a| * (C * weight R K y) := mul_le_mul_of_nonneg_left
            (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw y))) (abs_nonneg _)
          _ = _ := by ring
      have hv := sizeAt_eq_of_values (u := L z - L' z) (d (Real.sqrt 2) 1 z.1)
        (d (Real.sqrt (2 * (β : ℝ))) 0 z.2)
        (fun t => ⟨by rw [(exterior_fields_sub _ _ _ _).1, (hL z t).1,
          (hL' z t).1, ← mul_sub], by rw [(exterior_fields_sub _ _ _ _).2,
          (hL z t).2, (hL' z t).2, ← mul_sub]⟩) j y
      hv.trans_le ((add_le_add (hd hm hm4 hmR 1 z.1) (hd hμ hμ4 hμR 0 z.2)).trans_eq
        (by rw [mul_add C, add_mul])),
    fun f u v hu hv j y =>
      let D := fun (q : ℝ) (ν : Fin 2) (g : Ici (K : ℝ) →ᵇ ℝ) (t : ℝ) =>
        (∫ s in Ici t, kernel (some R) q ν t s * force K (q + ρ) g s) -
        (∫ s in Ici t, kernel none q ν t s * force K (q + ρ) g s)
      have hd {q : ℝ} (hq : ρ ≤ q) (hq4 : q ≤ 4) (hx : 8 ≤ q * R)
          (ν : Fin 2) (g : Ici (K : ℝ) →ᵇ ℝ) (hg : ‖g‖ ≤ ‖f‖) :
          Real.exp (q * (y : ℝ)) * |iteratedDerivWithin j.val (D q ν g) (Ici (K : ℝ)) y| ≤
          B * ‖f‖ * weight R K y :=
        have hδ : 4 * (ρ / 4) = ρ := by ring
        have hF := force_bound (q + ρ) g
        have hbnd (s : ℝ) (hs : s ∈ Ici (K : ℝ)) :
            |force K (q + ρ) g s| ≤ ‖f‖ * Real.exp (-(q + 4 * (ρ / 4)) * s) :=
          (hF.2 s hs).trans ((mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans_eq
            (by rw [hδ]))
        have h := (hgreen K R q hK hR hq hq4 hx ν ‖f‖ (norm_nonneg _) _ hF.1 hbnd
          y y.property).2.2 j.val (Nat.le_of_lt_succ j.isLt)
        comparison_unscale hρ (K.property.trans_le y.property)
          (mul_nonneg (mul_nonneg hB.le (norm_nonneg _)) (hw y)) (h.trans_eq (by rw [hδ, weight]))
      have he := sizeAt_eq_of_values (u := u - v) (D (Real.sqrt 2) 1 f.1)
        (D (Real.sqrt (2 * (β : ℝ))) 0 f.2)
        (fun t => ⟨by rw [(exterior_fields_sub _ _ _ _).1, (hu t).1.2, (hv t).1.2],
          by rw [(exterior_fields_sub _ _ _ _).2, (hu t).2.2, (hv t).2.2]⟩) j y
      he.trans_le ((add_le_add (hd hm hm4 hmR 1 f.1 (norm_fst_le f))
        (hd hμ hμ4 hμR 0 f.2 (norm_snd_le f))).trans
          (calc
            _ = (2 * B) * ‖f‖ * weight R K y := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (hw y)))⟩⟩

end GiantVortex.RightTail
end
