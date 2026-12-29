module

public import GiantVortex.PairedHalfLineC2Construction
public import GiantVortex.PairedHalfLineC2Exponential

/-! Restriction of genuine paired exponentially weighted second jets to a
later closed ray. The exponential coordinate is unshifted, so restriction
preserves each paired row bound and does not increase the sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.PairedHalfLineC2

/-- Restriction to a later closed ray preserves all physical jet coordinates
and does not increase the exact sum of paired suprema. -/
theorem exists_exp_restriction {a b p q : ℝ} (hab : a ≤ b)
    (z : Jet a (expWeight a p) (expWeight a q)) :
    ∃ u : Jet b (expWeight b p) (expWeight b q),
      (∀ (j : Fin 3) (x : Ici b),
        fieldG u j x = fieldG z j ⟨x, hab.trans x.property⟩ ∧
        fieldH u j x = fieldH z j ⟨x, hab.trans x.property⟩) ∧ ‖u‖ ≤ ‖z‖ := by
  let G : Fin 3 → ℝ → ℝ := fun j => HalfLineC1.extend (fieldG z j)
  let H : Fin 3 → ℝ → ℝ := fun j => HalfLineC1.extend (fieldH z j)
  have hsub : Ici b ⊆ Ici a := fun _ hx => hab.trans hx
  have hdG : ∀ (j : Fin 2) x, x ∈ Ici b →
      HasDerivWithinAt (G j.castSucc) (G j.succ x) (Ici b) x := by
    intro j x hx
    exact ((hasDerivWithinAt_fieldG z j ⟨x, hsub hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldG z j.succ) ⟨x, hsub hx⟩).symm).mono hsub
  have hdH : ∀ (j : Fin 2) x, x ∈ Ici b →
      HasDerivWithinAt (H j.castSucc) (H j.succ x) (Ici b) x := by
    intro j x hx
    exact ((hasDerivWithinAt_fieldH z j ⟨x, hsub hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldH z j.succ) ⟨x, hsub hx⟩).symm).mono hsub
  have hb : ∀ (j : Fin 3) (x : Ici b),
      |G j x / expWeight b p x| + |H j x / expWeight b q x| ≤ ‖z.val j‖ := by
    intro j x
    let xa : Ici a := ⟨x, hab.trans x.property⟩
    have hG : G j x = fieldG z j xa := HalfLineC1.extend_coe (fieldG z j) xa
    have hH : H j x = fieldH z j xa := HalfLineC1.extend_coe (fieldH z j) xa
    have hwG : expWeight b p x = expWeight a p xa := rfl
    have hwH : expWeight b q x = expWeight a q xa := rfl
    rw [hG, hH, hwG, hwH, fieldG_div_weight z j xa (expWeight_pos a p xa).ne',
      fieldH_div_weight z j xa (expWeight_pos a q xa).ne']
    simpa only [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using
      (z.val j).norm_coe_le_norm xa
  obtain ⟨u, hu, hnorm⟩ := exists_jet_of_bounds (a := b)
    (wG := expWeight b p) (wH := expWeight b q) (G := G) (H := H)
    (fun j => ‖z.val j‖) (fun x => (expWeight_pos b p x).ne')
    (fun x => (expWeight_pos b q x).ne') (fun j => norm_nonneg (z.val j))
    (fun j => (HalfLineC1.extend (fieldG z j)).continuous.continuousOn)
    (fun j => (HalfLineC1.extend (fieldH z j)).continuous.continuousOn) hdG hdH hb
  refine ⟨u, ?_, ?_⟩
  · intro j x
    exact ⟨(hu j x).1.trans (HalfLineC1.extend_coe (fieldG z j) ⟨x, hab.trans x.property⟩),
      (hu j x).2.trans (HalfLineC1.extend_coe (fieldH z j) ⟨x, hab.trans x.property⟩)⟩
  · have hz : ‖z‖ = ∑ j : Fin 3, ‖z.val j‖ := PiLp.norm_eq_of_L1 z.val
    exact hnorm.trans_eq hz.symm

/-- Any two coordinate-preserving restrictions coincide; no extra bound is
required of either candidate. -/
theorem exp_restriction_unique {a b p q : ℝ} (hab : a ≤ b)
    (z : Jet a (expWeight a p) (expWeight a q))
    {u v : Jet b (expWeight b p) (expWeight b q)}
    (hu : ∀ (j : Fin 3) (x : Ici b),
      fieldG u j x = fieldG z j ⟨x, hab.trans x.property⟩ ∧
      fieldH u j x = fieldH z j ⟨x, hab.trans x.property⟩)
    (hv : ∀ (j : Fin 3) (x : Ici b),
      fieldG v j x = fieldG z j ⟨x, hab.trans x.property⟩ ∧
      fieldH v j x = fieldH z j ⟨x, hab.trans x.property⟩) : u = v := by
  exact ext (fun x => (expWeight_pos b p x).ne') (fun x => (expWeight_pos b q x).ne')
    (fun j x => (hu j x).1.trans (hv j x).1.symm)
    (fun j x => (hu j x).2.trans (hv j x).2.symm)

/-- The coordinate-preserving, norm-nonincreasing restriction exists uniquely. -/
theorem exists_unique_exp_restriction {a b p q : ℝ} (hab : a ≤ b)
    (z : Jet a (expWeight a p) (expWeight a q)) :
    ∃! u : Jet b (expWeight b p) (expWeight b q),
      (∀ (j : Fin 3) (x : Ici b),
        fieldG u j x = fieldG z j ⟨x, hab.trans x.property⟩ ∧
        fieldH u j x = fieldH z j ⟨x, hab.trans x.property⟩) ∧ ‖u‖ ≤ ‖z‖ := by
  obtain ⟨u, hu, hnorm⟩ := exists_exp_restriction hab z
  refine ⟨u, ⟨hu, hnorm⟩, ?_⟩
  intro v hv
  exact exp_restriction_unique hab z hv.1 hu

end GiantVortex.PairedHalfLineC2
end
