module

public import GiantVortex.ExteriorBesselGreenResponse
public import GiantVortex.ExteriorSpaceRealization
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Realization of the actual Green responses in the paired exponential C² carrier. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

/-- Each actual Green response has a continuous derivative family with a
common weighted bound, including the endpoint and its inhomogeneous equation. -/
theorem exists_uniform_green_jet_family (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      ∀ R Y A : ℝ, 1 ≤ R → 0 ≤ Y → 1 ≤ (q : ℝ) * R → 0 ≤ A →
      ∀ ν : Fin 2, ∀ F : ℝ → ℝ, ContinuousOn F (Ici Y) →
      (∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + ρ) * t)) →
      let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
      let g : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * (R + z))
      ∃ V : Fin 3 → ℝ → ℝ,
        (∀ j, ContinuousOn (V j) (Ici Y)) ∧
        (∀ (j : Fin 2) x, x ∈ Ici Y →
          HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici Y) x) ∧
        (∀ (j : Fin 3) x, x ∈ Ici Y →
          Real.exp ((q : ℝ) * x) * |V j x| ≤ C * A * Real.exp (-ρ * Y)) ∧
        (∀ x ∈ Ici Y, V 0 x =
          ∫ t in Ici x, (R + t) * (f x * g t - g x * f t) * F t) ∧
        (∀ x ∈ Ici Y, V 2 x = (-1 / (R + x)) * V 1 x +
          ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * V 0 x + F x) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_green_response_jet_bound ρ hρ
  refine ⟨C, hC, ?_⟩
  intro q hq hq4 R Y A hR hY hqR hA ν F hF hFb f g
  let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
  let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
  let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
  let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
  let a : ℝ → ℝ := fun t => (R + t) * g t * F t
  let b : ℝ → ℝ := fun t => (R + t) * f t * F t
  let U₀ : ℝ → ℝ := fun x => f x * (∫ t in Ici x, a t) - g x * (∫ t in Ici x, b t)
  let U₁ : ℝ → ℝ := fun x => fp x * (∫ t in Ici x, a t) - gp x * (∫ t in Ici x, b t)
  let U₂ : ℝ → ℝ := fun x => (-1 / (R + x)) * U₁ x +
    ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * U₀ x + F x
  let V : Fin 3 → ℝ → ℝ := ![U₀, U₁, U₂]
  have hder : (∀ x ∈ Ici Y, HasDerivWithinAt U₀ (U₁ x) (Ici Y) x) ∧
      (∀ x ∈ Ici Y, HasDerivWithinAt U₁ (U₂ x) (Ici Y) x) ∧
      ContinuousOn U₂ (Ici Y) :=
    normalized_green_response_derivatives q ν hR hY hqR hρ hA hF hFb
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact fun x hx => (hder.1 x hx).continuousWithinAt
    · exact fun x hx => (hder.2.1 x hx).continuousWithinAt
    · exact hder.2.2
  · intro j x hx
    fin_cases j
    · exact hder.1 x hx
    · exact hder.2.1 x hx
  · intro j x hx
    have hsum : Real.exp ((q : ℝ) * x) * (|U₀ x| + |U₁ x| + |U₂ x|) ≤
        C * A * Real.exp (-ρ * x) := hbound q hq hq4 R Y A hR hY hqR hA ν F hF hFb x hx
    have hj : |V j x| ≤ |U₀ x| + |U₁ x| + |U₂ x| := by
      fin_cases j
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    refine ((mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le).trans hsum).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hρ.le))) (mul_nonneg hC.le hA)
  · intro x hx
    exact (normalized_green_response_integral q ν hR hY hqR hρ hA hF hFb x hx).2
  · intro x _
    rfl

/-- A bound on each paired weighted order realizes the exact exterior carrier
with the corresponding three-order norm bound. -/
theorem exists_exterior_pair_of_jet_bounds (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    {G H : Fin 3 → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hcG : ∀ j, ContinuousOn (G j) (Ici (Y : ℝ)))
    (hcH : ∀ j, ContinuousOn (H j) (Ici (Y : ℝ)))
    (hdG : ∀ (j : Fin 2) x, x ∈ Ici (Y : ℝ) →
      HasDerivWithinAt (G j.castSucc) (G j.succ x) (Ici (Y : ℝ)) x)
    (hdH : ∀ (j : Fin 2) x, x ∈ Ici (Y : ℝ) →
      HasDerivWithinAt (H j.castSucc) (H j.succ x) (Ici (Y : ℝ)) x)
    (hb : ∀ (j : Fin 3) (y : Ici (Y : ℝ)),
      Real.exp (Real.sqrt 2 * (y : ℝ)) * |G j y| +
        Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |H j y| ≤ B) :
    ∃ z : ExteriorC2Space β Y,
      (∀ j y, PairedHalfLineC2.fieldG z j y = G j y ∧
        PairedHalfLineC2.fieldH z j y = H j y) ∧ ‖z‖ ≤ 3 * B := by
  have hbq (j : Fin 3) (y : Ici (Y : ℝ)) :
      |G j y / PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2) y| +
        |H j y / PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))) y| ≤ B := by
    simpa only [PairedHalfLineC2.expWeight, ContinuousMap.coe_mk, abs_div, abs_mul,
      Real.abs_exp, neg_mul, mul_neg, Real.exp_neg, div_inv_eq_mul, mul_comm] using hb j y
  obtain ⟨z, hz, hzn⟩ := PairedHalfLineC2.exists_jet_of_bounds
    (a := (Y : ℝ)) (wG := PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2))
    (wH := PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))))
    (fun _ : Fin 3 => B)
    (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
    (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
    (fun _ => hB) hcG hcH hdG hdH hbq
  refine ⟨z, hz, hzn.trans_eq ?_⟩
  simp only [Fin.sum_univ_three]
  ring

/-- The two actual Green responses realize the paired source carrier with one
uniform Schur constant, literal integrability and both inhomogeneous equations. -/
theorem exists_uniform_exterior_green_pair (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      ρ ≤ Real.sqrt 2 → ρ ≤ Real.sqrt (2 * (β : ℝ)) → 1 ≤ (R : ℝ) →
      1 ≤ Real.sqrt 2 * (R : ℝ) → 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ AG AH : ℝ, 0 ≤ AG → 0 ≤ AH → ∀ FG FH : ℝ → ℝ,
      ContinuousOn FG (Ici (Y : ℝ)) → ContinuousOn FH (Ici (Y : ℝ)) →
      (∀ t ∈ Ici (Y : ℝ), |FG t| ≤ AG * Real.exp (-(Real.sqrt 2 + ρ) * t)) →
      (∀ t ∈ Ici (Y : ℝ), |FH t| ≤ AH * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t)) →
      let KG : ℝ → ℝ → ℝ := fun x t => ((R : ℝ) + t) *
        ((∫ s in Ioi (0 : ℝ), Real.cosh s *
          Real.exp (-(Real.sqrt 2 * ((R : ℝ) + x)) * Real.cosh s)) *
          I 1 (Real.sqrt 2 * ((R : ℝ) + t)) -
        I 1 (Real.sqrt 2 * ((R : ℝ) + x)) *
          (∫ s in Ioi (0 : ℝ), Real.cosh s *
            Real.exp (-(Real.sqrt 2 * ((R : ℝ) + t)) * Real.cosh s)))
      let KH : ℝ → ℝ → ℝ := fun x t => ((R : ℝ) + t) *
        ((∫ s in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x)) * Real.cosh s)) *
          I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + t)) -
        I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + x)) *
          (∫ s in Ioi (0 : ℝ),
            Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + t)) * Real.cosh s)))
      ∃ z : ExteriorC2Space β Y, ‖z‖ ≤ C * (AG + AH) * Real.exp (-ρ * (Y : ℝ)) ∧
        ∀ x : Ici (Y : ℝ),
          IntegrableOn (fun t => KG x t * FG t) (Ici (x : ℝ)) ∧
          IntegrableOn (fun t => KH x t * FH t) (Ici (x : ℝ)) ∧
          PairedHalfLineC2.fieldG z 0 x = ∫ t in Ici (x : ℝ), KG x t * FG t ∧
          PairedHalfLineC2.fieldH z 0 x = ∫ t in Ici (x : ℝ), KH x t * FH t ∧
          PairedHalfLineC2.fieldG z 2 x + PairedHalfLineC2.fieldG z 1 x / ((R : ℝ) + x) -
            (2 + 1 / ((R : ℝ) + x) ^ 2) * PairedHalfLineC2.fieldG z 0 x = FG x ∧
          PairedHalfLineC2.fieldH z 2 x + PairedHalfLineC2.fieldH z 1 x / ((R : ℝ) + x) -
            (2 * (β : ℝ)) * PairedHalfLineC2.fieldH z 0 x = FH x := by
  obtain ⟨C, hC, hfamily⟩ := exists_uniform_green_jet_family ρ hρ
  refine ⟨3 * C, mul_pos (by norm_num) hC, ?_⟩
  intro β R Y hρm hρμ hR hmR hμR AG AH hAG hAH FG FH hFG hFH hFGb hFHb KG KH
  have hm4 : Real.sqrt (2 : ℝ) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ4 : Real.sqrt (2 * (β : ℝ)) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  obtain ⟨G, hcG, hdG, hbG, hvG, heG⟩ := hfamily exteriorMagneticRate hρm hm4
    R Y AG hR Y.property.le hmR hAG 1 FG hFG hFGb
  obtain ⟨H, hcH, hdH, hbH, hvH, heH⟩ := hfamily (exteriorScalarRate β) hρμ hμ4
    R Y AH hR Y.property.le hμR hAH 0 FH hFH hFHb
  have hB : 0 ≤ C * (AG + AH) * Real.exp (-ρ * (Y : ℝ)) :=
    mul_nonneg (mul_nonneg hC.le (add_nonneg hAG hAH)) (Real.exp_pos _).le
  obtain ⟨z, hz, hzn⟩ := exists_exterior_pair_of_jet_bounds β Y hB hcG hcH hdG hdH
    (fun j y => (add_le_add (hbG j y y.property) (hbH j y y.property)).trans_eq (by ring))
  refine ⟨z, hzn.trans_eq (by ring), ?_⟩
  intro x
  have hiG := (normalized_green_response_integral exteriorMagneticRate 1 hR
    Y.property.le hmR hρ hAG hFG hFGb x x.property).1
  have hiH := (normalized_green_response_integral (exteriorScalarRate β) 0 hR
    Y.property.le hμR hρ hAH hFH hFHb x x.property).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [KG, exteriorMagneticRate, Fin.val_one, pow_one] using hiG
  · simpa only [KH, exteriorScalarRate, Fin.val_zero, pow_zero, one_mul] using hiH
  · rw [(hz 0 x).1]
    simpa only [KG, exteriorMagneticRate, Fin.val_one, pow_one] using hvG x x.property
  · rw [(hz 0 x).2]
    simpa only [KH, exteriorScalarRate, Fin.val_zero, pow_zero, one_mul] using hvH x x.property
  · have he := heG x x.property
    simp only [exteriorMagneticRate, Fin.val_one, Nat.cast_one, one_pow] at he
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
    rw [(hz 2 x).1, (hz 1 x).1, (hz 0 x).1, he]
    ring
  · have he := heH x x.property
    simp only [exteriorScalarRate, Fin.val_zero, Nat.cast_zero] at he
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) β.property.1.le),
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at he
    rw [(hz 2 x).2, (hz 1 x).2, (hz 0 x).2, he]
    ring

end GiantVortex.ModifiedBessel
end
