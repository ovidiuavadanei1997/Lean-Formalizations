module

public import GiantVortex.ExteriorEquations
public import GiantVortex.PairedHalfLineC2Construction
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Backward finite-interval uniqueness for the actual nonlinear exterior equations. -/

public section
open Set
namespace GiantVortex

/-- Continuous linear coefficients on a finite interval give terminal uniqueness,
including genuine within derivatives at the endpoints. -/
theorem linear_terminal_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {A : ℝ → E →L[ℝ] E} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu : ContinuousOn u (Icc a b))
    (hdu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hb : u b = 0) : ∀ t ∈ Icc a b, u t = 0 := by
  let Ac : C(Icc a b, E →L[ℝ] E) :=
    ⟨fun t => A (t : ℝ), continuousOn_iff_continuous_domRestrict.mp hA⟩
  let K : NNReal := ‖Ac‖₊
  have hL : ∀ t ∈ Ioc a b, LipschitzOnWith K (A t) (univ : Set E) := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := A t) (K := K) (Ac.norm_coe_le_norm ⟨t, ht.1.le, ht.2⟩)).lipschitzOnWith
  apply ODE_solution_unique_of_mem_Icc_left (s := fun _ => (univ : Set E)) hL hu
    (fun t ht => (hdu t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : E)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hb

private theorem continuousOn_clm_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {D : Set ℝ} {f : ℝ → E →L[ℝ] F} {g : ℝ → E →L[ℝ] G}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun x => (f x).prod (g x)) D :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hf.prodMk hg)

/-- A coupled scalar second-order linear system with zero terminal position and
velocity vanishes on the whole finite interval. Coefficient bounds are derived. -/
theorem coupled_terminal_zero {a b : ℝ} {p q r s t : ℝ → ℝ}
    {G Gp H Hp : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hs : ContinuousOn s (Icc a b))
    (ht : ContinuousOn t (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hGp : ContinuousOn Gp (Icc a b))
    (hH : ContinuousOn H (Icc a b)) (hHp : ContinuousOn Hp (Icc a b))
    (hdG : ∀ x ∈ Icc a b, HasDerivWithinAt G (Gp x) (Icc a b) x)
    (hdGp : ∀ x ∈ Icc a b,
      HasDerivWithinAt Gp (p x * Gp x + q x * G x + r x * H x) (Icc a b) x)
    (hdH : ∀ x ∈ Icc a b, HasDerivWithinAt H (Hp x) (Icc a b) x)
    (hdHp : ∀ x ∈ Icc a b,
      HasDerivWithinAt Hp (p x * Hp x + s x * G x + t x * H x) (Icc a b) x)
    (hGb : G b = 0) (hGpb : Gp b = 0) (hHb : H b = 0) (hHpb : Hp b = 0) :
    ∀ x ∈ Icc a b, G x = 0 ∧ Gp x = 0 ∧ H x = 0 ∧ Hp x = 0 := by
  let E := (ℝ × ℝ) × (ℝ × ℝ)
  let p₀ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p₁ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p₂ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p₃ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let A : ℝ → E →L[ℝ] E := fun x =>
    (p₁.prod (p x • p₁ + q x • p₀ + r x • p₂)).prod
      (p₃.prod (p x • p₃ + s x • p₀ + t x • p₂))
  have hc₁ : ContinuousOn (fun x => p₁.prod (p x • p₁ + q x • p₀ + r x • p₂)) (Icc a b) :=
    continuousOn_clm_prod continuousOn_const
      (((hp.smul continuousOn_const).add (hq.smul continuousOn_const)).add
        (hr.smul continuousOn_const))
  have hc₂ : ContinuousOn (fun x => p₃.prod (p x • p₃ + s x • p₀ + t x • p₂)) (Icc a b) :=
    continuousOn_clm_prod continuousOn_const
      (((hp.smul continuousOn_const).add (hs.smul continuousOn_const)).add
        (ht.smul continuousOn_const))
  have hcA : ContinuousOn A (Icc a b) := continuousOn_clm_prod hc₁ hc₂
  have hdz (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => ((G y, Gp y), (H y, Hp y)))
        (A x ((G x, Gp x), (H x, Hp x))) (Icc a b) x := by
    exact ((hdG x hx).prodMk (hdGp x hx)).prodMk ((hdH x hx).prodMk (hdHp x hx))
  have hz := linear_terminal_zero hcA ((hG.prodMk hGp).prodMk (hH.prodMk hHp)) hdz
    (show ((G b, Gp b), (H b, Hp b)) = (0 : E) by rw [hGb, hGpb, hHb, hHpb]; rfl)
  intro x hx
  have he := hz x hx
  exact ⟨congrArg (fun v : E => v.1.1) he, congrArg (fun v : E => v.1.2) he,
    congrArg (fun v : E => v.2.1) he, congrArg (fun v : E => v.2.2) he⟩

/-- Equality of the actual Cauchy data at a finite right endpoint propagates
backward for the nonlinear exterior equations; no norm-ball hypothesis is used. -/
theorem exteriorEquations_backward_eq (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z v : ExteriorC2Space β Y)
    (hz : ExteriorEquations R z) (hv : ExteriorEquations R v)
    (b : Ici (Y : ℝ))
    (hb : ∀ j : Fin 2,
      PairedHalfLineC2.fieldG z j.castSucc b = PairedHalfLineC2.fieldG v j.castSucc b ∧
      PairedHalfLineC2.fieldH z j.castSucc b = PairedHalfLineC2.fieldH v j.castSucc b) :
    ∀ x : Ici (Y : ℝ), (x : ℝ) ≤ (b : ℝ) →
      PairedHalfLineC2.fieldG z 0 x = PairedHalfLineC2.fieldG v 0 x ∧
      PairedHalfLineC2.fieldH z 0 x = PairedHalfLineC2.fieldH v 0 x := by
  let G : Fin 3 → C(ℝ, ℝ) := fun j => HalfLineC1.extend (PairedHalfLineC2.fieldG z j)
  let H : Fin 3 → C(ℝ, ℝ) := fun j => HalfLineC1.extend (PairedHalfLineC2.fieldH z j)
  let V : Fin 3 → C(ℝ, ℝ) := fun j => HalfLineC1.extend (PairedHalfLineC2.fieldG v j)
  let W : Fin 3 → C(ℝ, ℝ) := fun j => HalfLineC1.extend (PairedHalfLineC2.fieldH v j)
  let p : ℝ → ℝ := fun x => -1 / ((R : ℝ) + x)
  let q : ℝ → ℝ := fun x => 2 + 1 / ((R : ℝ) + x) ^ 2 - 4 * H 0 x + 2 * H 0 x ^ 2
  let r : ℝ → ℝ := fun x => -4 * V 0 x + 2 * V 0 x * (H 0 x + W 0 x)
  let s : ℝ → ℝ := fun x => (G 0 x + V 0 x) * (H 0 x - 1)
  let t : ℝ → ℝ := fun x => 2 * (β : ℝ) + V 0 x ^ 2 -
    3 * (β : ℝ) * (H 0 x + W 0 x) +
    (β : ℝ) * (H 0 x ^ 2 + H 0 x * W 0 x + W 0 x ^ 2)
  have hsub : Icc (Y : ℝ) (b : ℝ) ⊆ Ici (Y : ℝ) := fun _ hx => hx.1
  have hden (x : ℝ) (hx : x ∈ Icc (Y : ℝ) (b : ℝ)) : (R : ℝ) + x ≠ 0 :=
    (add_pos R.property (Y.property.trans_le hx.1)).ne'
  have hc : ContinuousOn (fun x : ℝ => (R : ℝ) + x) (Icc (Y : ℝ) (b : ℝ)) :=
    continuousOn_const.add continuousOn_id
  have hcp : ContinuousOn p (Icc (Y : ℝ) (b : ℝ)) := continuousOn_const.div hc hden
  have hcq : ContinuousOn q (Icc (Y : ℝ) (b : ℝ)) :=
    (((continuousOn_const.add (continuousOn_const.div (hc.pow 2)
      (fun x hx => pow_ne_zero 2 (hden x hx)))).sub
        (continuousOn_const.mul (H 0).continuous.continuousOn)).add
          (continuousOn_const.mul ((H 0).continuous.continuousOn.pow 2)))
  have hcr : ContinuousOn r (Icc (Y : ℝ) (b : ℝ)) :=
    (continuousOn_const.mul (V 0).continuous.continuousOn).add
      ((continuousOn_const.mul (V 0).continuous.continuousOn).mul
        ((H 0).continuous.continuousOn.add (W 0).continuous.continuousOn))
  have hcs : ContinuousOn s (Icc (Y : ℝ) (b : ℝ)) :=
    ((G 0).continuous.continuousOn.add (V 0).continuous.continuousOn).mul
      ((H 0).continuous.continuousOn.sub continuousOn_const)
  have hct : ContinuousOn t (Icc (Y : ℝ) (b : ℝ)) :=
    ((continuousOn_const.add ((V 0).continuous.continuousOn.pow 2)).sub
      (continuousOn_const.mul ((H 0).continuous.continuousOn.add (W 0).continuous.continuousOn))).add
        (continuousOn_const.mul ((((H 0).continuous.continuousOn.pow 2).add
          ((H 0).continuous.continuousOn.mul (W 0).continuous.continuousOn)).add
            ((W 0).continuous.continuousOn.pow 2)))
  have hdG (j : Fin 2) (x : ℝ) (hx : x ∈ Icc (Y : ℝ) (b : ℝ)) :
      HasDerivWithinAt (fun y => G j.castSucc y - V j.castSucc y)
        (G j.succ x - V j.succ x) (Icc (Y : ℝ) (b : ℝ)) x := by
    have hd := ((PairedHalfLineC2.hasDerivWithinAt_fieldG z j ⟨x, hx.1⟩).sub
      (PairedHalfLineC2.hasDerivWithinAt_fieldG v j ⟨x, hx.1⟩)).mono hsub
    dsimp only [G, V]
    rw [HalfLineC1.extend_coe _ ⟨x, hx.1⟩, HalfLineC1.extend_coe _ ⟨x, hx.1⟩]
    exact hd
  have hdH (j : Fin 2) (x : ℝ) (hx : x ∈ Icc (Y : ℝ) (b : ℝ)) :
      HasDerivWithinAt (fun y => H j.castSucc y - W j.castSucc y)
        (H j.succ x - W j.succ x) (Icc (Y : ℝ) (b : ℝ)) x := by
    have hd := ((PairedHalfLineC2.hasDerivWithinAt_fieldH z j ⟨x, hx.1⟩).sub
      (PairedHalfLineC2.hasDerivWithinAt_fieldH v j ⟨x, hx.1⟩)).mono hsub
    dsimp only [H, W]
    rw [HalfLineC1.extend_coe _ ⟨x, hx.1⟩, HalfLineC1.extend_coe _ ⟨x, hx.1⟩]
    exact hd
  have heq (x : ℝ) (hx : x ∈ Icc (Y : ℝ) (b : ℝ)) :
      G 2 x - V 2 x = p x * (G 1 x - V 1 x) + q x * (G 0 x - V 0 x) + r x * (H 0 x - W 0 x) ∧
      H 2 x - W 2 x = p x * (H 1 x - W 1 x) + s x * (G 0 x - V 0 x) + t x * (H 0 x - W 0 x) := by
    obtain ⟨hzG, hzH⟩ := hz ⟨x, hx.1⟩
    obtain ⟨hvG, hvH⟩ := hv ⟨x, hx.1⟩
    dsimp only at hzG hzH hvG hvH
    dsimp only [G, V, H, W, p, q, r, s, t]
    simp only [HalfLineC1.extend_coe _ ⟨x, hx.1⟩]
    constructor
    · linear_combination hzG - hvG
    · linear_combination hzH - hvH
  have heGb : G 0 b - V 0 b = 0 := by
    simpa only [G, V, HalfLineC1.extend_coe, sub_eq_zero, Fin.castSucc_zero, Fin.castSucc_one] using (hb 0).1
  have heGpb : G 1 b - V 1 b = 0 := by
    simpa only [G, V, HalfLineC1.extend_coe, sub_eq_zero, Fin.castSucc_zero, Fin.castSucc_one] using (hb 1).1
  have heHb : H 0 b - W 0 b = 0 := by
    simpa only [H, W, HalfLineC1.extend_coe, sub_eq_zero, Fin.castSucc_zero, Fin.castSucc_one] using (hb 0).2
  have heHpb : H 1 b - W 1 b = 0 := by
    simpa only [H, W, HalfLineC1.extend_coe, sub_eq_zero, Fin.castSucc_zero, Fin.castSucc_one] using (hb 1).2
  have hzero := coupled_terminal_zero hcp hcq hcr hcs hct
    ((G 0).continuous.sub (V 0).continuous).continuousOn
    ((G 1).continuous.sub (V 1).continuous).continuousOn
    ((H 0).continuous.sub (W 0).continuous).continuousOn
    ((H 1).continuous.sub (W 1).continuous).continuousOn
    (hdG 0) (fun x hx => (hdG 1 x hx).congr_deriv (heq x hx).1)
    (hdH 0) (fun x hx => (hdH 1 x hx).congr_deriv (heq x hx).2)
    heGb heGpb heHb heHpb
  intro x hxb
  have hresult := hzero x ⟨x.property, hxb⟩
  simpa only [Pi.sub_apply, G, V, H, W, HalfLineC1.extend_coe, sub_eq_zero] using
    And.intro hresult.1 hresult.2.2.1

/-- Actual equality on a later ray determines the whole exterior solution. -/
theorem exteriorEquations_eq_of_tail_eq (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z v : ExteriorC2Space β Y)
    (hz : ExteriorEquations R z) (hv : ExteriorEquations R v)
    (b : Ici (Y : ℝ))
    (htail : ∀ (j : Fin 2) (x : Ici (Y : ℝ)), (b : ℝ) ≤ (x : ℝ) →
      PairedHalfLineC2.fieldG z j.castSucc x = PairedHalfLineC2.fieldG v j.castSucc x ∧
      PairedHalfLineC2.fieldH z j.castSucc x = PairedHalfLineC2.fieldH v j.castSucc x) :
    z = v := by
  have hall (x : Ici (Y : ℝ)) :
      PairedHalfLineC2.fieldG z 0 x = PairedHalfLineC2.fieldG v 0 x ∧
      PairedHalfLineC2.fieldH z 0 x = PairedHalfLineC2.fieldH v 0 x := by
    rcases le_total (x : ℝ) (b : ℝ) with hxb | hbx
    · exact exteriorEquations_backward_eq R z v hz hv b (fun j => htail j b le_rfl) x hxb
    · exact htail 0 x hbx
  exact PairedHalfLineC2.ext_value
    (fun x => (PairedHalfLineC2.expWeight_pos _ _ x).ne')
    (fun x => (PairedHalfLineC2.expWeight_pos _ _ x).ne')
    (ContinuousMap.ext (fun x => (hall x).1)) (ContinuousMap.ext (fun x => (hall x).2))

end GiantVortex
end
