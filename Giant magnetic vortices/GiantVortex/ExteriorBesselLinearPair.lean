module

public import GiantVortex.ExteriorBesselLinearModes
public import GiantVortex.ExteriorBesselGreenJets
public import GiantVortex.Frozen.ExteriorMagneticCoefficientV1
public import GiantVortex.Frozen.ExteriorScalarCoefficientV1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact homogeneous exterior pair in the genuine weighted C² carrier. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

/-- Actual amplitude-scaled homogeneous derivative families with a common bound. -/
theorem exists_uniform_homogeneous_jet_family :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ioi (0 : ℝ), (q : ℝ) ≤ 4 →
      ∀ R Y : ℝ, 1 ≤ R → 0 ≤ Y → 1 ≤ (q : ℝ) * R → ∀ a : ℝ, ∀ ν : Fin 2,
      let A := Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R)
      ∃ V : Fin 3 → ℝ → ℝ,
        (∀ j, ContinuousOn (V j) (Ici Y)) ∧
        (∀ (j : Fin 2) x, x ∈ Ici Y →
          HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici Y) x) ∧
        (∀ (j : Fin 3) x, x ∈ Ici Y →
          Real.exp ((q : ℝ) * x) * |V j x| ≤ C * |a|) ∧
        (∀ x ∈ Ici Y, V 0 x = a * (A * ∫ t in Ioi (0 : ℝ),
          Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + x)) * Real.cosh t))) ∧
        (∀ x ∈ Ici Y, V 2 x = (-1 / (R + x)) * V 1 x +
          ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * V 0 x) := by
  obtain ⟨C, hC, hfamily⟩ := exists_uniform_renormalized_decaying_jets
  refine ⟨C, hC, ?_⟩
  intro q hq4 R Y hR hY hqR a ν A
  let f : ℝ → ℝ := fun z => A * ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
  let B : Fin 3 → ℝ → ℝ := ![f, deriv f, deriv (deriv f)]
  let V : Fin 3 → ℝ → ℝ := fun j x => a * B j x
  have hreg := hfamily q hq4 R hR hqR Y hY ν
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact fun x hx => ((hreg.2 x hx).1.const_mul a).continuousAt.continuousWithinAt
    · exact fun x hx => ((hreg.2 x hx).2.1.const_mul a).continuousAt.continuousWithinAt
    · exact hreg.1.const_mul a
  · intro j x hx
    fin_cases j
    · exact ((hreg.2 x hx).1.const_mul a).hasDerivWithinAt
    · exact ((hreg.2 x hx).2.1.const_mul a).hasDerivWithinAt
  · intro j x hx
    have hj : |B j x| ≤ |f x| + |deriv f x| + |deriv (deriv f) x| := by
      fin_cases j
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hb : Real.exp ((q : ℝ) * x) * |B j x| ≤ C :=
      (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le).trans (hreg.2 x hx).2.2
    change Real.exp ((q : ℝ) * x) * |a * B j x| ≤ C * |a|
    rw [abs_mul]
    calc
      _ = |a| * (Real.exp ((q : ℝ) * x) * |B j x|) := by ring
      _ ≤ |a| * C := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := mul_comm _ _
  · intro x _
    rfl
  · intro x hx
    have hRx : 0 < R + x := by
      linarith only [hR, hY, show Y ≤ x from hx]
    change a * deriv (deriv f) x = (-1 / (R + x)) * (a * deriv f x) +
      ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * (a * f x)
    rw [(renormalized_mode_second_ode q R x hRx ν).deriv]
    ring

/-- The public magnetic coefficient gives the exact normalized linear field. -/
theorem magnetic_linear_term_eq_integral (n : ℕ) (hn : 0 < n)
    (R Y : Ioi (0 : ℝ)) (Ahat : ℝ) (x : Ici (Y : ℝ)) :
    (n : ℝ) / ((R : ℝ) + (x : ℝ)) *
      (exteriorMagneticCoefficient n hn R Ahat *
        exteriorMagneticDecay (exteriorRadialCoordinate R Y x)) =
      Ahat * (Real.sqrt (2 * Real.sqrt 2 * (R : ℝ) / Real.pi) *
        Real.exp (Real.sqrt 2 * (R : ℝ)) *
        ∫ t in Ioi (0 : ℝ), Real.cosh t *
          Real.exp (-(Real.sqrt 2 * ((R : ℝ) + (x : ℝ))) * Real.cosh t)) := by
  change (n : ℝ) / (exteriorRadialCoordinate R Y x : ℝ) *
    (magneticCoefficient exteriorMagneticRate R ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ Ahat *
      k1 exteriorMagneticRate (exteriorRadialCoordinate R Y x)) = _
  refine (normalized_magnetic_linear_term exteriorMagneticRate R
    ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ (exteriorRadialCoordinate R Y x) Ahat).trans ?_
  rw [K_one_eq_integral]
  simp only [exteriorMagneticRate, exteriorRadialCoordinate, ContinuousMap.coe_mk]
  ring

/-- The public scalar coefficient gives the exact scalar linear field. -/
theorem scalar_linear_term_eq_integral (β : Ioo (0 : ℝ) 4)
    (R Y : Ioi (0 : ℝ)) (Bhat : ℝ) (x : Ici (Y : ℝ)) :
    exteriorScalarCoefficient β R Bhat * exteriorScalarDecay β (exteriorRadialCoordinate R Y x) =
      Bhat * (Real.sqrt (2 * Real.sqrt (2 * (β : ℝ)) * (R : ℝ) / Real.pi) *
        Real.exp (Real.sqrt (2 * (β : ℝ)) * (R : ℝ)) *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (x : ℝ))) * Real.cosh t)) := by
  change (Real.sqrt (2 * Real.sqrt (2 * (β : ℝ)) * (R : ℝ) / Real.pi) *
    Real.exp (Real.sqrt (2 * (β : ℝ)) * (R : ℝ)) * Bhat) *
    K 0 ⟨Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (x : ℝ)),
      mul_pos (exteriorScalarRate β).property (exteriorRadialCoordinate R Y x).property⟩ = _
  rw [K_zero_eq_integral]
  ring

/-- The exact homogeneous pair belongs to the source carrier with a uniform norm. -/
theorem exists_uniform_exterior_linear_pair :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ R Y : Ioi (0 : ℝ), 1 ≤ (R : ℝ) →
      1 ≤ Real.sqrt 2 * (R : ℝ) → 1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ Ahat Bhat : ℝ, ∃ z : ExteriorC2Space β Y,
        ‖z‖ ≤ C * (|Ahat| + |Bhat|) ∧ ∀ x : Ici (Y : ℝ),
          PairedHalfLineC2.fieldG z 0 x = (n : ℝ) / ((R : ℝ) + (x : ℝ)) *
            (exteriorMagneticCoefficient n hn R Ahat *
              exteriorMagneticDecay (exteriorRadialCoordinate R Y x)) ∧
          PairedHalfLineC2.fieldH z 0 x =
            exteriorScalarCoefficient β R Bhat * exteriorScalarDecay β (exteriorRadialCoordinate R Y x) ∧
          PairedHalfLineC2.fieldG z 2 x + PairedHalfLineC2.fieldG z 1 x / ((R : ℝ) + x) -
            (2 + 1 / ((R : ℝ) + x) ^ 2) * PairedHalfLineC2.fieldG z 0 x = 0 ∧
          PairedHalfLineC2.fieldH z 2 x + PairedHalfLineC2.fieldH z 1 x / ((R : ℝ) + x) -
            (2 * (β : ℝ)) * PairedHalfLineC2.fieldH z 0 x = 0 := by
  obtain ⟨C, hC, hfamily⟩ := exists_uniform_homogeneous_jet_family
  refine ⟨3 * C, mul_pos (by norm_num) hC, ?_⟩
  intro β n hn R Y hR hmR hμR Ahat Bhat
  have hm4 : Real.sqrt (2 : ℝ) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ4 : Real.sqrt (2 * (β : ℝ)) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  obtain ⟨G, hcG, hdG, hbG, hvG, heG⟩ := hfamily exteriorMagneticRate hm4
    R Y hR Y.property.le hmR Ahat 1
  obtain ⟨H, hcH, hdH, hbH, hvH, heH⟩ := hfamily (exteriorScalarRate β) hμ4
    R Y hR Y.property.le hμR Bhat 0
  have hB : 0 ≤ C * (|Ahat| + |Bhat|) :=
    mul_nonneg hC.le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  obtain ⟨z, hz, hzn⟩ := exists_exterior_pair_of_jet_bounds β Y hB hcG hcH hdG hdH
    (fun j y => (add_le_add (hbG j y y.property) (hbH j y y.property)).trans_eq (by ring))
  refine ⟨z, hzn.trans_eq (by ring), ?_⟩
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hz 0 x).1, magnetic_linear_term_eq_integral]
    simpa only [exteriorMagneticRate, Fin.val_one, pow_one] using hvG x x.property
  · rw [(hz 0 x).2, scalar_linear_term_eq_integral]
    simpa only [exteriorScalarRate, Fin.val_zero, pow_zero, one_mul] using hvH x x.property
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
