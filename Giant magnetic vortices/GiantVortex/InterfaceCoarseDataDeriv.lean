module

public import GiantVortex.InterfaceJacobiConjugationDeriv
public import GiantVortex.InterfaceSpectralRates
public import GiantVortex.CoarseLPDamping
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual source Data constructed from the SAME common constants of the
proved joint order-zero/order-one operator estimate. Its order-zero projection
is genuinely used in norm_R_le; the full joint estimate remains an output.
The derivative component is not claimed necessary for LP integral calculus.
The earlier canonical InterfaceCoarseData module is preserved byte-exact. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceCoarseDataDeriv

open InterfaceSpectralRates

local notation "P" => Ioo (0 : ℝ) 4

/-- Genuine guarded spectral-coordinate Data, with the literal zeroWeight
comparison. No coefficient or contraction conclusion is an outer premise. -/
theorem exists_uniform_source_data (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ mStar γ C YLP : ℝ,
      0 < mStar ∧ 0 < mStar / 2 ∧ 0 < γ ∧ 0 < C ∧ 1 ≤ YLP ∧
      ∃ d : (Y : Ici YLP) → J → CoarseLP.Data (Y : ℝ),
        (∀ (Y : Ici YLP) (β : J),
          (d Y β).m = mass (β : P) ∧ (d Y β).μ = mStar / 2 ∧
          (d Y β).γ = γ ∧ (d Y β).C = C ∧
          (d Y β).R = InterfaceJacobiConjugation.conjugatedRemainder (β : P)) ∧
        (∀ (Y : Ici YLP) (β : J) (i : Fin 2), mStar ≤ (d Y β).m i) ∧
        (∀ (Y : Ici YLP) (β : J),
          CoarseLP.bound (d Y β) ≤ (4 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ∧
          (4 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ≤ (1 / 2 : ℝ) ∧
          CoarseLP.bound (CoarseLP.zeroWeight (d Y β)) ≤
            (2 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ∧
          (2 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ≤ (1 / 2 : ℝ)) ∧
        (∀ (Y : Ici YLP) (β : J),
          ‖CoarseLP.linearPart (d Y β)‖ ≤ (1 / 2 : ℝ) ∧
          ‖CoarseLP.linearPart (CoarseLP.zeroWeight (d Y β))‖ ≤ (1 / 2 : ℝ)) ∧
        (∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
          ‖InterfaceJacobiConjugation.conjugatedRemainder β y‖ +
            ‖deriv (InterfaceJacobiConjugation.conjugatedRemainder β) y‖ ≤
              C * Real.exp (-γ * y)) := by
  obtain ⟨mStar, Δ, ell, hmStar, _, _, _, hmass⟩ :=
    exists_uniform_mass_gap (closure J) hJ
  obtain ⟨γ, C, hγ, hC, hR01⟩ :=
    InterfaceJacobiConjugationDeriv.exists_uniform_remainder_deriv_tail_bound J hJ
  have hR (β : P) (hβ : β ∈ J) (y : ℝ) (hy : 1 ≤ y) :
      ‖InterfaceJacobiConjugation.conjugatedRemainder β y‖ ≤ C * Real.exp (-γ * y) :=
    (le_add_of_nonneg_right
      (norm_nonneg (deriv (InterfaceJacobiConjugation.conjugatedRemainder β) y))).trans
        (hR01 β hβ y hy)
  have hμ : 0 < mStar / 2 := by positivity
  have hexp : Tendsto (fun y : ℝ => Real.exp (-γ * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hγ))
  have hlim : Tendsto (fun y : ℝ => (4 * C / mStar) * Real.exp (-γ * y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (4 * C / mStar)
  have hev : ∀ᶠ y : ℝ in atTop,
      (4 * C / mStar) * Real.exp (-γ * y) < (1 / 2 : ℝ) :=
    hlim.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨R, hsmall⟩ := eventually_atTop.mp hev
  let YLP : ℝ := max 1 R
  have hYLP : 1 ≤ YLP := le_max_left _ _
  have hm (β : J) (i : Fin 2) : mStar ≤ mass (β : P) i :=
    ((hmass (β : P) (subset_closure β.property)).1 i).1
  let d : (Y : Ici YLP) → J → CoarseLP.Data (Y : ℝ) := fun Y β =>
    { m := mass (β : P)
      μ := mStar / 2
      γ := γ
      C := C
      R := InterfaceJacobiConjugation.conjugatedRemainder (β : P)
      mu_nonneg := hμ.le
      mu_lt := fun i => by linarith only [hmStar, hm β i]
      gamma_pos := hγ
      C_nonneg := hC.le
      continuousOn_R :=
        (InterfaceJacobiConjugation.continuous_conjugatedRemainder (β : P)).continuousOn
      norm_R_le := fun s hs => hR (β : P) β.property s (hYLP.trans (Y.property.trans hs)) }
  have hfour (Y : Ici YLP) :
      (4 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ≤ (1 / 2 : ℝ) :=
    (hsmall (Y : ℝ) ((le_max_right 1 R).trans Y.property)).le
  have htwo (Y : Ici YLP) :
      (2 * C / mStar) * Real.exp (-γ * (Y : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply le_trans ?_ (hfour Y)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply div_le_div_of_nonneg_right _ hmStar.le
    linarith only [hC]
  have hweighted (Y : Ici YLP) (β : J) :
      CoarseLP.bound (d Y β) ≤ (4 * C / mStar) * Real.exp (-γ * (Y : ℝ)) := by
    let a : ℝ := min (mass (β : P) 0) (mass (β : P) 1)
    have ha : mStar ≤ a := le_min (hm β 0) (hm β 1)
    have hminus : mStar / 2 ≤ a - mStar / 2 := by linarith only [ha]
    have hplus : mStar / 2 ≤ a + mStar / 2 := by linarith only [ha, hmStar]
    have hnum : 0 ≤ C * Real.exp (-γ * (Y : ℝ)) := mul_nonneg hC.le (Real.exp_pos _).le
    change C * Real.exp (-γ * (Y : ℝ)) *
      (1 / (a - mStar / 2) + 1 / (a + mStar / 2)) ≤ _
    calc
      _ ≤ C * Real.exp (-γ * (Y : ℝ)) * (1 / (mStar / 2) + 1 / (mStar / 2)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (one_div_le_one_div_of_le hμ hminus)
            (one_div_le_one_div_of_le hμ hplus)) hnum
      _ = _ := by field_simp [ne_of_gt hmStar]; ring
  have hunweighted (Y : Ici YLP) (β : J) :
      CoarseLP.bound (CoarseLP.zeroWeight (d Y β)) ≤
        (2 * C / mStar) * Real.exp (-γ * (Y : ℝ)) := by
    let a : ℝ := min (mass (β : P) 0) (mass (β : P) 1)
    have ha : mStar ≤ a := le_min (hm β 0) (hm β 1)
    have hnum : 0 ≤ C * Real.exp (-γ * (Y : ℝ)) := mul_nonneg hC.le (Real.exp_pos _).le
    change C * Real.exp (-γ * (Y : ℝ)) * (1 / (a - 0) + 1 / (a + 0)) ≤ _
    simp only [sub_zero, add_zero]
    calc
      _ ≤ C * Real.exp (-γ * (Y : ℝ)) * (1 / mStar + 1 / mStar) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (one_div_le_one_div_of_le hmStar ha)
            (one_div_le_one_div_of_le hmStar ha)) hnum
      _ = _ := by ring
  refine ⟨mStar, γ, C, YLP, hmStar, hμ, hγ, hC, hYLP, d, ?_, ?_, ?_, ?_, hR01⟩
  · intro Y β
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro Y β i
    exact hm β i
  · intro Y β
    exact ⟨hweighted Y β, hfour Y, hunweighted Y β, htwo Y⟩
  · intro Y β
    exact ⟨(CoarseLP.norm_linearPart_le (d Y β)).trans ((hweighted Y β).trans (hfour Y)),
      (CoarseLP.norm_linearPart_le (CoarseLP.zeroWeight (d Y β))).trans
        ((hunweighted Y β).trans (htwo Y))⟩

end GiantVortex.InterfaceCoarseDataDeriv

end
