module

public import GiantVortex.ExteriorC2Space
public import GiantVortex.PairedHalfLineC2Construction

/-! Every actual continuous C² jet family with finite paired exterior
suprema has a unique realization in the literal exterior normed carrier. -/

noncomputable section
public section
open Set
namespace GiantVortex

/-- Source-finite paired C² families realize uniquely, with the exact source norm. -/
theorem existsUnique_exteriorC2Space_of_bddAbove
    (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    (G H : Fin 3 → ℝ → ℝ)
    (hcG : ∀ j, ContinuousOn (G j) (Ici (Y : ℝ)))
    (hcH : ∀ j, ContinuousOn (H j) (Ici (Y : ℝ)))
    (hdG : ∀ (j : Fin 2) x, x ∈ Ici (Y : ℝ) →
      HasDerivWithinAt (G j.castSucc) (G j.succ x) (Ici (Y : ℝ)) x)
    (hdH : ∀ (j : Fin 2) x, x ∈ Ici (Y : ℝ) →
      HasDerivWithinAt (H j.castSucc) (H j.succ x) (Ici (Y : ℝ)) x)
    (hb : ∀ j, BddAbove (range (fun y : Ici (Y : ℝ) =>
      Real.exp (Real.sqrt 2 * (y : ℝ)) * |G j y| +
        Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |H j y|))) :
    ∃! z : ExteriorC2Space β Y,
      (∀ j y, PairedHalfLineC2.fieldG z j y = G j y ∧
        PairedHalfLineC2.fieldH z j y = H j y) ∧
      ‖z‖ = ∑ j : Fin 3, ⨆ y : Ici (Y : ℝ),
        (Real.exp (Real.sqrt 2 * (y : ℝ)) * |G j y| +
          Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |H j y|) := by
  let F (j : Fin 3) (y : Ici (Y : ℝ)) : ℝ :=
    Real.exp (Real.sqrt 2 * (y : ℝ)) * |G j y| +
      Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |H j y|
  let B (j : Fin 3) : ℝ := ⨆ y : Ici (Y : ℝ), F j y
  have hne (j : Fin 3) : (range (F j)).Nonempty :=
    ⟨F j ⟨(Y : ℝ), le_rfl⟩, mem_range_self (f := F j) ⟨(Y : ℝ), le_rfl⟩⟩
  have hsup (j : Fin 3) : IsLUB (range (F j)) (B j) :=
    isLUB_csSup (hne j) (hb j)
  have hB (j : Fin 3) : 0 ≤ B j :=
    (add_nonneg
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg (G j (Y : ℝ))))
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg (H j (Y : ℝ))))).trans
        ((hsup j).1 (mem_range_self (f := F j) ⟨(Y : ℝ), le_rfl⟩))
  have hbq (j : Fin 3) (y : Ici (Y : ℝ)) :
      |G j y / PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2) y| +
        |H j y / PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))) y| ≤
      B j := by
    simpa only [B, F, PairedHalfLineC2.expWeight, ContinuousMap.coe_mk, abs_div, abs_mul,
      Real.abs_exp, neg_mul, mul_neg, Real.exp_neg, div_inv_eq_mul, mul_comm] using
      le_ciSup (hb j) y
  obtain ⟨z, hz, _⟩ := PairedHalfLineC2.exists_jet_of_bounds
    (a := (Y : ℝ))
    (wG := PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2))
    (wH := PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))))
    B (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
      (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne') hB hcG hcH hdG hdH hbq
  have hG (j : Fin 3) (y : Ici (Y : ℝ)) : PairedHalfLineC2.fieldG z j y = G j y :=
    (hz j y).1
  have hH (j : Fin 3) (y : Ici (Y : ℝ)) : PairedHalfLineC2.fieldH z j y = H j y :=
    (hz j y).2
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · simpa only [hG, hH] using PairedHalfLineC2.norm_eq_exponential z
  · intro v hv
    exact PairedHalfLineC2.ext
      (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
      (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
      (fun j y => (hv.1 j y).1.trans (hG j y).symm)
      (fun j y => (hv.1 j y).2.trans (hH j y).symm)

end GiantVortex
end
