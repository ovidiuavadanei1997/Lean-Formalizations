module

public import GiantVortex.InterfaceSpectralRates
public import GiantVortex.InterfaceGaugeFasterDecay
public import GiantVortex.InterfaceJacobiCoefficientContinuity
public import GiantVortex.CoupledJostOperatorContinuity
public import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped BigOperators Topology

namespace GiantVortex.InterfaceJostData

open InterfaceSpectralRates InterfaceJacobiCoefficients

local notation "P" => Ioo (0 : ℝ) 4

/-- The two literal source channels retain their asymmetric couplings. -/
@[expose] noncomputable def coefficient (β : P) (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![q11 β s, q12 β s], ![q21 β s, q22 β s]]

/-- Actual normalized mode weights; no ordering of the two masses is chosen. -/
@[expose] noncomputable def modeWeight (β : P) (j i : Fin 2) : ℝ :=
  max (mass β i) (mass β j)

theorem modeWeight_self (β : P) (j : Fin 2) : modeWeight β j j = mass β j :=
  max_self _

theorem modeWeight_ge (β : P) (j i : Fin 2) :
    mass β i ≤ modeWeight β j i ∧ mass β j ≤ modeWeight β j i :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem modeWeight_pos (β : P) (j i : Fin 2) : 0 < modeWeight β j i :=
  (mass_pos β i).trans_le (modeWeight_ge β j i).1

theorem modeWeight_le_twice_sqrt_two (β : P) (j i : Fin 2) :
    modeWeight β j i ≤ 2 * Real.sqrt 2 :=
  max_le (mass_lt_twice_sqrt_two β i).le (mass_lt_twice_sqrt_two β j).le

theorem continuous_modeWeight (j i : Fin 2) :
    Continuous (fun β : P => modeWeight β j i) :=
  ((continuous_apply i).comp continuous_mass).max
    ((continuous_apply j).comp continuous_mass)

/-- Genuine continuous-map restriction to a typed ray; there is no extension
or coefficient estimate asserted at an off-ray source point. -/
@[expose] noncomputable def coefficientMap (Y : ℝ) (β : P) (i k : Fin 2) :
    C(Ici Y, ℝ) :=
  ⟨fun s => coefficient β (s : ℝ) i k, by
    have hc : Continuous (fun s : ℝ => coefficient β s i k) := by
      obtain ⟨h11, h12, h21, h22⟩ := coefficients_contDiff β
      fin_cases i <;> fin_cases k
      · exact h11.continuous
      · exact h12.continuous
      · exact h21.continuous
      · exact h22.continuous
    exact hc.comp continuous_subtype_val⟩

theorem coefficientMap_apply (Y : ℝ) (β : P) (i k : Fin 2) (s : Ici Y) :
    coefficientMap Y β i k s = coefficient β (s : ℝ) i k := rfl

/-- All four scalar CMap values are the actual canonical coefficients. -/
theorem coefficientMap_values (Y : ℝ) (β : P) (s : Ici Y) :
    coefficientMap Y β 0 0 s = q11 β (s : ℝ) ∧
    coefficientMap Y β 0 1 s = q12 β (s : ℝ) ∧
    coefficientMap Y β 1 0 s = q21 β (s : ℝ) ∧
    coefficientMap Y β 1 1 s = q22 β (s : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Actual joint coefficient continuity, at any fixed cutoff. -/
theorem coefficientMap_joint_continuous
    (J : Set P) (hJ : IsCompact (closure J)) (Y : ℝ) (i k : Fin 2) :
    Continuous (fun z : J × Ici Y => coefficientMap Y (z.1 : P) i k z.2) := by
  simp only [coefficientMap_apply]
  obtain ⟨h11, h12, h21, h22, _⟩ :=
    InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ
  have hp : Continuous (fun z : J × Ici Y => (z.1, (z.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  fin_cases i <;> fin_cases k
  · change Continuous (fun z : J × Ici Y => q11 (z.1 : P) (z.2 : ℝ))
    exact Continuous.comp
      (g := fun z : J × ℝ => q11 (z.1 : P) z.2)
      (f := fun z : J × Ici Y => (z.1, (z.2 : ℝ))) h11 hp
  · change Continuous (fun z : J × Ici Y => q12 (z.1 : P) (z.2 : ℝ))
    exact Continuous.comp
      (g := fun z : J × ℝ => q12 (z.1 : P) z.2)
      (f := fun z : J × Ici Y => (z.1, (z.2 : ℝ))) h12 hp
  · change Continuous (fun z : J × Ici Y => q21 (z.1 : P) (z.2 : ℝ))
    exact Continuous.comp
      (g := fun z : J × ℝ => q21 (z.1 : P) z.2)
      (f := fun z : J × Ici Y => (z.1, (z.2 : ℝ))) h21 hp
  · change Continuous (fun z : J × Ici Y => q22 (z.1 : P) (z.2 : ℝ))
    exact Continuous.comp
      (g := fun z : J × ℝ => q22 (z.1 : P) z.2)
      (f := fun z : J × Ici Y => (z.1, (z.2 : ℝ))) h22 hp

private theorem weight_spread {β : P} {Δ : ℝ}
    (hΔ : |mass β 0 - mass β 1| ≤ Δ) (j i k : Fin 2) :
    |modeWeight β j i - modeWeight β j k| ≤ Δ := by
  have hmass : |mass β i - mass β k| ≤ Δ := by
    fin_cases i <;> fin_cases k
    · simpa only [sub_self, abs_zero] using (abs_nonneg (mass β 0 - mass β 1)).trans hΔ
    · exact hΔ
    · change |mass β 1 - mass β 0| ≤ Δ
      calc
        |mass β 1 - mass β 0| = |mass β 0 - mass β 1| := abs_sub_comm _ _
        _ ≤ Δ := hΔ
    · simpa only [sub_self, abs_zero] using (abs_nonneg (mass β 0 - mass β 1)).trans hΔ
  exact (abs_max_sub_max_le_abs (mass β i) (mass β k) (mass β j)).trans hmass

private theorem denominator_lower {β : P} {mStar σ : ℝ}
    (hmStar : 0 < mStar) (hσ : 0 < σ)
    (hm : ∀ i : Fin 2, mStar ≤ mass β i) (j i : Fin 2) :
    σ * (2 * mStar + σ) ≤ (modeWeight β j i + σ) ^ 2 - mass β i ^ 2 := by
  have h1 : σ ≤ modeWeight β j i - mass β i + σ := by
    linarith only [(modeWeight_ge β j i).1]
  have h2 : 2 * mStar + σ ≤ modeWeight β j i + mass β i + σ := by
    linarith only [(modeWeight_ge β j i).1, hm i]
  calc
    _ ≤ (modeWeight β j i - mass β i + σ) *
        (modeWeight β j i + mass β i + σ) :=
      mul_le_mul h1 h2 (by positivity) (hσ.le.trans h1)
    _ = _ := by ring

private theorem weighted_row {β : P} {Y0 γ M0 ell Δ σ : ℝ}
    (hY0 : 1 ≤ Y0) (hM0 : 0 ≤ M0)
    (hσγ : σ ≤ γ) (hσell : σ ≤ ell - Δ)
    (hΔ : |mass β 0 - mass β 1| ≤ Δ)
    (hq : ∀ s : ℝ, Y0 ≤ s →
      (|q11 β s| + |q22 β s| ≤ M0 * Real.exp (-γ * s)) ∧
      (|q12 β s| + |q21 β s| ≤ M0 * Real.exp (-ell * s)))
    (j i : Fin 2) (s : ℝ) (hs : Y0 ≤ s) :
    (∑ k : Fin 2, |coefficient β s i k| *
      Real.exp ((modeWeight β j i - modeWeight β j k) * s)) ≤
      (2 * M0) * Real.exp (-σ * s) := by
  have hs0 : 0 ≤ s := zero_le_one.trans (hY0.trans hs)
  have hqs := hq s hs
  have hdiag (i : Fin 2) : |coefficient β s i i| ≤ M0 * Real.exp (-γ * s) := by
    fin_cases i
    · change |q11 β s| ≤ _
      linarith only [hqs.1, abs_nonneg (q22 β s)]
    · change |q22 β s| ≤ _
      linarith only [hqs.1, abs_nonneg (q11 β s)]
  have hoff (i k : Fin 2) (hne : k ≠ i) :
      |coefficient β s i k| ≤ M0 * Real.exp (-ell * s) := by
    fin_cases i <;> fin_cases k
    · exact False.elim (hne rfl)
    · change |q12 β s| ≤ _
      linarith only [hqs.2, abs_nonneg (q21 β s)]
    · change |q21 β s| ≤ _
      linarith only [hqs.2, abs_nonneg (q12 β s)]
    · exact False.elim (hne rfl)
  have hterm (k : Fin 2) :
      |coefficient β s i k| * Real.exp ((modeWeight β j i - modeWeight β j k) * s) ≤
      M0 * Real.exp (-σ * s) := by
    by_cases hki : k = i
    · subst k
      simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
      exact (hdiag i).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hσγ, hs0])) hM0)
    · have hdiff : modeWeight β j i - modeWeight β j k ≤ Δ :=
        (le_abs_self _).trans (weight_spread hΔ j i k)
      have hrate : -ell + (modeWeight β j i - modeWeight β j k) ≤ -σ := by
        linarith only [hσell, hdiff]
      have he : Real.exp (-ell * s) *
          Real.exp ((modeWeight β j i - modeWeight β j k) * s) ≤ Real.exp (-σ * s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hrate, hs0])
      calc
        _ ≤ (M0 * Real.exp (-ell * s)) *
            Real.exp ((modeWeight β j i - modeWeight β j k) * s) :=
          mul_le_mul_of_nonneg_right (hoff i k hki) (Real.exp_pos _).le
        _ = M0 * (Real.exp (-ell * s) *
            Real.exp ((modeWeight β j i - modeWeight β j k) * s)) := by ring
        _ ≤ M0 * Real.exp (-σ * s) := mul_le_mul_of_nonneg_left he hM0
  calc
    _ ≤ ∑ _k : Fin 2, M0 * Real.exp (-σ * s) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

theorem exists_uniform_source_data (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ mStar σ M Y0 YJ : ℝ,
      0 < mStar ∧ 0 < σ ∧ 0 < M ∧ 1 ≤ Y0 ∧ Y0 ≤ YJ ∧
      ∃ d : (Y : Ici Y0) → J → Fin 2 → CoupledJostOperator.Data (Y : ℝ),
        (∀ (Y : Ici Y0) (β : J) (j : Fin 2),
          (d Y β j).m = mass (β : P) ∧
          (d Y β j).r = modeWeight (β : P) j ∧
          (d Y β j).σ = σ ∧ (d Y β j).M = M ∧
          (d Y β j).Q = coefficientMap (Y : ℝ) (β : P)) ∧
        (∀ (Y : Ici Y0) (β : J) (j i : Fin 2),
          mStar ≤ (d Y β j).m i ∧
          σ * (2 * mStar + σ) ≤ ((d Y β j).r i + σ) ^ 2 - (d Y β j).m i ^ 2) ∧
        (∀ (Y : Ici Y0) (β : J) (j : Fin 2),
          CoupledJostOperator.bound (d Y β j) ≤
            M * Real.exp (-σ * (Y : ℝ)) / (σ * (2 * mStar + σ))) ∧
        (∀ (Y : Ici Y0), YJ ≤ (Y : ℝ) → ∀ (β : J) (j : Fin 2),
          CoupledJostOperator.bound (d Y β j) ≤ (1 / 2 : ℝ) ∧
          ‖CoupledJostOperator.operator (d Y β j)‖ ≤ (1 / 2 : ℝ)) ∧
        (∀ (Y : Ici Y0) (j i : Fin 2), Continuous (fun β : J => (d Y β j).m i)) ∧
        (∀ (Y : Ici Y0) (j i : Fin 2), Continuous (fun β : J => (d Y β j).r i)) ∧
        (∀ (Y : Ici Y0) (j i k : Fin 2),
          Continuous (fun z : J × Ici (Y : ℝ) => (d Y z.1 j).Q i k z.2)) ∧
        (∀ (Y : Ici Y0) (j : Fin 2),
          Continuous (fun β : J => CoupledJostOperator.operator (d Y β j))) := by
  obtain ⟨mStar, Δ, ell, hmStar, hΔ, hΔell, hell2, hmass⟩ :=
    exists_uniform_mass_gap (closure J) hJ
  have hell : 0 < ell := hΔ.trans_lt hΔell
  obtain ⟨Y0, γ, M0, hY0, hγ, hM0, hq⟩ :=
    InterfaceGaugeFasterDecay.exists_uniform_separated_coefficient_bounds J hJ ell hell hell2
  let σ : ℝ := min γ (ell - Δ)
  let M : ℝ := 2 * M0
  have hσ : 0 < σ := lt_min hγ (sub_pos.mpr hΔell)
  have hM : 0 < M := mul_pos (by norm_num) hM0
  have hm (β : J) (i : Fin 2) : mStar ≤ mass (β : P) i :=
    ((hmass (β : P) (subset_closure β.property)).1 i).1
  let d : (Y : Ici Y0) → J → Fin 2 → CoupledJostOperator.Data (Y : ℝ) := fun Y β j =>
    { m := mass (β : P)
      r := modeWeight (β : P) j
      σ := σ
      M := M
      Q := coefficientMap (Y : ℝ) (β : P)
      rate_pos := mass_pos (β : P)
      weight_ge := fun i => (modeWeight_ge (β : P) j i).1
      gain_pos := hσ
      M_nonneg := hM.le
      row_bound := fun i s => weighted_row hY0 hM0.le (min_le_left _ _) (min_le_right _ _)
        (hmass (β : P) (subset_closure β.property)).2
        (hq (β : P) β.property) j i (s : ℝ) (Y.property.trans s.property) }
  have hD : 0 < σ * (2 * mStar + σ) := by positivity
  have hden (Y : Ici Y0) (β : J) (j i : Fin 2) :
      σ * (2 * mStar + σ) ≤ ((d Y β j).r i + σ) ^ 2 - (d Y β j).m i ^ 2 :=
    denominator_lower hmStar hσ (hm β) j i
  have hb (Y : Ici Y0) (β : J) (j : Fin 2) :
      CoupledJostOperator.bound (d Y β j) ≤
        M * Real.exp (-σ * (Y : ℝ)) / (σ * (2 * mStar + σ)) := by
    have hn : 0 ≤ M * Real.exp (-σ * (Y : ℝ)) := mul_nonneg hM.le (Real.exp_pos _).le
    change max (_ / _) (_ / _) ≤ _
    apply max_le
    · exact div_le_div_of_nonneg_left hn hD (hden Y β j 0)
    · exact div_le_div_of_nonneg_left hn hD (hden Y β j 1)
  have hexp : Tendsto (fun y : ℝ => Real.exp (-σ * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hσ))
  have hlim : Tendsto (fun Y : ℝ => M * Real.exp (-σ * Y) / (σ * (2 * mStar + σ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hexp.const_mul M).div_const (σ * (2 * mStar + σ))
  have hev : ∀ᶠ Y : ℝ in atTop,
      M * Real.exp (-σ * Y) / (σ * (2 * mStar + σ)) < (1 / 2 : ℝ) :=
    hlim.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  let YJ : ℝ := max Y0 R
  refine ⟨mStar, σ, M, Y0, YJ, hmStar, hσ, hM, hY0, le_max_left _ _, d,
    ?_, ?_, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y β j
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro Y β j i
    exact ⟨hm β i, hden Y β j i⟩
  · intro Y hY β j
    have hhalf : CoupledJostOperator.bound (d Y β j) ≤ (1 / 2 : ℝ) :=
      (hb Y β j).trans (hR (Y : ℝ) ((le_max_right Y0 R).trans hY)).le
    exact ⟨hhalf, (CoupledJostOperator.norm_operator_le (d Y β j)).trans hhalf⟩
  · intro Y j i
    exact ((continuous_apply i).comp continuous_mass).comp continuous_subtype_val
  · intro Y j i
    exact (continuous_modeWeight j i).comp continuous_subtype_val
  · intro Y j i k
    exact coefficientMap_joint_continuous J hJ (Y : ℝ) i k
  · intro Y j
    exact CoupledJostOperatorContinuity.continuous_operator (fun β : J => d Y β j)
      hσ hM.le hmStar (fun _ => rfl) (fun _ => rfl) hm
      (fun i => ((continuous_apply i).comp continuous_mass).comp continuous_subtype_val)
      (fun i => (continuous_modeWeight j i).comp continuous_subtype_val)
      (fun i k => coefficientMap_joint_continuous J hJ (Y : ℝ) i k)

end GiantVortex.InterfaceJostData

end
