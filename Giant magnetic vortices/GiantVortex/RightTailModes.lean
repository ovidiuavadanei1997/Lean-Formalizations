module

public import GiantVortex.RightTailData
import GiantVortex.ExteriorBesselLinearPair
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two homogeneous right-tail modes in the paired weighted C² space.
The inputs are the full coefficients, before translating by the CHMO pair. -/

public section
open Set
namespace GiantVortex.RightTail
open PairedHalfLineC2

private theorem planar_jets {q : ℝ} (hq : 0 < q) (hq4 : q ≤ 4) (K a : ℝ) :
    ∃ V : Fin 3 → ℝ → ℝ,
      (∀ j, ContinuousOn (V j) (Ici K)) ∧
      (∀ (j : Fin 2) x, x ∈ Ici K →
        HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici K) x) ∧
      (∀ j x, x ∈ Ici K → Real.exp (q * x) * |V j x| ≤ 16 * |a|) ∧
      (∀ x ∈ Ici K, V 0 x = a * Real.exp (-q * x)) :=
  let V : Fin 3 → ℝ → ℝ := fun j x => (-q) ^ j.val * a * Real.exp (-q * x)
  have he (x : ℝ) := ((hasDerivAt_id' x).const_mul (-q)).exp
  have hp (j : Fin 3) : q ^ j.val ≤ 16 :=
    (pow_le_pow_left₀ hq.le hq4 j.val).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
        (show j.val ≤ 2 from Nat.le_of_lt_succ j.isLt)).trans_eq (by norm_num))
  ⟨V, fun j x _ => ((he x).const_mul _).continuousAt.continuousWithinAt,
    fun j x _ => (((he x).const_mul ((-q) ^ j.val * a)).congr_deriv
      (show _ = (-q) ^ (j.val + 1) * a * Real.exp (-q * x) by ring)).hasDerivWithinAt,
    fun j x _ => calc
      Real.exp (q * x) * |(-q) ^ j.val * a * Real.exp (-q * x)| =
          q ^ j.val * |a| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hq, Real.abs_exp,
          mul_left_comm, neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 16 * |a| := mul_le_mul_of_nonneg_right (hp j) (abs_nonneg _),
    fun x _ => by simp only [V, Fin.val_zero, pow_zero, one_mul]⟩

private theorem uniform_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Option ℝ) (q : Ioi (0 : ℝ)), (q : ℝ) ≤ 4 →
      large r q → ∀ (K : Ioi (0 : ℝ)) (a : ℝ) (ν : Fin 2),
      ∃ V : Fin 3 → ℝ → ℝ,
        (∀ j, ContinuousOn (V j) (Ici (K : ℝ))) ∧
        (∀ (j : Fin 2) x, x ∈ Ici (K : ℝ) →
          HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici (K : ℝ)) x) ∧
        (∀ j x, x ∈ Ici (K : ℝ) → Real.exp ((q : ℝ) * x) * |V j x| ≤ C * |a|) ∧
        (∀ x ∈ Ici (K : ℝ), V 0 x = a * mode r q ν x) :=
  let ⟨C, hC, hjet⟩ := ModifiedBessel.exists_uniform_homogeneous_jet_family
  ⟨max 16 C, hC.trans_le (le_max_right _ _), fun r q hq4 hr K a ν =>
    match r with
    | none =>
      let ⟨V, hc, hd, hb, hv⟩ := planar_jets q.property hq4 K a
      ⟨V, hc, hd, fun j x hx => (hb j x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)), hv⟩
    | some R =>
      let ⟨hR, hqR⟩ := hr R rfl
      let ⟨V, hc, hd, hb, hv, _⟩ := hjet q hq4 R K hR K.property.le
        (le_trans (by norm_num : (1 : ℝ) ≤ 8) hqR) a ν
      ⟨V, hc, hd, fun j x hx => (hb j x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)), hv⟩⟩

private theorem combine_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (u v : E) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) :
    ∃ L : (ℝ × ℝ) →L[ℝ] E, ∀ z, ‖L z‖ ≤ C * (|z.1| + |z.2|) ∧
      L z = z.1 • u + z.2 • v :=
  have hn {w : E} (hw : ‖w‖ ≤ C) (a : ℝ) : ‖a • w‖ ≤ C * |a| := calc
    ‖a • w‖ = |a| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |a| * C := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = _ := mul_comm _ _
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v,
    fun z => ⟨(norm_add_le (z.1 • u) (z.2 • v)).trans
      ((add_le_add (hn hu z.1) (hn hv z.2)).trans_eq (mul_add _ _ _).symm), rfl⟩⟩

private theorem combine_modes {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {C : ℝ}
    (g h : ℝ → ℝ)
    (huv : ∀ a b : ℝ, ∃ u : ExteriorC2Space β K,
      ‖u‖ ≤ C * (|a| + |b|) ∧ ∀ y : Ici (K : ℝ),
        fieldG u 0 y = a * g y ∧ fieldH u 0 y = b * h y) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K,
      ∀ z, ‖L z‖ ≤ C * (|z.1| + |z.2|) ∧ ∀ y : Ici (K : ℝ),
        fieldG (L z) 0 y = z.1 * g y ∧ fieldH (L z) 0 y = z.2 * h y :=
  let ⟨u, hnu, hu⟩ := huv 1 0
  let ⟨v, hnv, hv⟩ := huv 0 1
  let ⟨L, hL⟩ := combine_linear (C := C) u v
    (hnu.trans_eq (by rw [abs_one, abs_zero, add_zero, mul_one]))
    (hnv.trans_eq (by rw [abs_one, abs_zero, zero_add, mul_one]))
  ⟨L, fun z => ⟨(hL z).1, fun y =>
    have aux (w x t : ℝ) : w * (z.1 * x + z.2 * t) =
        z.1 * (w * x) + z.2 * (w * t) := by ring
    have hg : fieldG (z.1 • u + z.2 • v) 0 y =
        z.1 * fieldG u 0 y + z.2 * fieldG v 0 y :=
      aux (expWeight K (Real.sqrt 2) y) (u.val 0 y).fst (v.val 0 y).fst
    have hh : fieldH (z.1 • u + z.2 • v) 0 y =
        z.1 * fieldH u 0 y + z.2 * fieldH v 0 y :=
      aux (expWeight K (Real.sqrt (2 * (β : ℝ))) y) (u.val 0 y).snd (v.val 0 y).snd
    ⟨by rw [(hL z).2, hg, (hu y).1, (hv y).1, one_mul, zero_mul, mul_zero, add_zero],
      by rw [(hL z).2, hh, (hu y).2, (hv y).2, zero_mul, one_mul, mul_zero, zero_add]⟩⟩⟩

/-- A common bound for both homogeneous solution operators. The two
amplitudes are independent and the estimate includes all derivative orders. -/
theorem exists_modes (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (r : Option ℝ),
      1 ≤ (K : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      large r (Real.sqrt 2) → large r (Real.sqrt (2 * (β : ℝ))) →
      ∃ L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K,
        ∀ z, ‖L z‖ ≤ C * (|z.1| + |z.2|) ∧ ∀ y : Ici (K : ℝ),
          fieldG (L z) 0 y = z.1 * mode r (Real.sqrt 2) 1 y ∧
          fieldH (L z) 0 y = z.2 * mode r (Real.sqrt (2 * (β : ℝ))) 0 y :=
  let ⟨C, hC, hjet⟩ := uniform_jets
  ⟨3 * C, mul_pos (by norm_num) hC, fun β K r _ hgap hG hH =>
    have hm : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hμ : Real.sqrt (2 * (β : ℝ)) ≤ 4 := by
      linarith only [hm, hρ, (lt_min_iff.mp hgap).2]
    combine_modes (mode r (Real.sqrt 2) 1) (mode r (Real.sqrt (2 * (β : ℝ))) 0)
      fun a b =>
        let ⟨G, hcG, hdG, hbG, hvG⟩ := hjet r exteriorMagneticRate
          (hm.trans (by norm_num)) hG K a 1
        let ⟨H, hcH, hdH, hbH, hvH⟩ := hjet r (exteriorScalarRate β) hμ hH K b 0
        have hB := mul_nonneg hC.le (add_nonneg (abs_nonneg a) (abs_nonneg b))
        let ⟨u, hu, hnu⟩ := ModifiedBessel.exists_exterior_pair_of_jet_bounds β K hB
          hcG hcH hdG hdH (fun j y => (add_le_add (hbG j y y.property)
            (hbH j y y.property)).trans_eq (mul_add _ _ _).symm)
        ⟨u, hnu.trans_eq (mul_assoc _ _ _).symm, fun y =>
          ⟨(hu 0 y).1.trans (hvG y y.property), (hu 0 y).2.trans (hvH y y.property)⟩⟩⟩

end GiantVortex.RightTail
end
