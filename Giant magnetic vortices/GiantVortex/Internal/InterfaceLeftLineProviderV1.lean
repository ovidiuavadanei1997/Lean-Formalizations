module

public import GiantVortex.LeftlineSourceCoupledModeFamilyV1
public import GiantVortex.LeftlineGlobalAdmissibleModeExtensionV1
public import GiantVortex.LeftlineGlobalRawSourceProportionalityV1
public import GiantVortex.LeftlineActualGlobalModeCauchyLineV1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.Internal

theorem interface_left_line_v1 :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β Y => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J →
      ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ Y : ℝ, Y₀ ≤ Y →
          ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            ∀ β : J,
              ell β 0 = 1 ∧
              leftData β.val Y =
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ∧
              Module.finrank ℝ
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ))) = 1 ∧
              |ell β 1| ≤ C * Real.exp (-c * Y ^ 2) ∧
              |ell β 2 -
                (Real.sqrt (β.val : ℝ) * Y -
                  (Real.sqrt (β.val : ℝ) - 1) / (2 * Y))| ≤ C / Y ^ 3 ∧
              |ell β 3| ≤ C * Real.exp (-c * Y ^ 2) :=
by
  classical
  dsimp only
  intro J hJ
  obtain ⟨R, klo, Lh, Uh, Cr, Lp, Up, Lp1, Up1, δ, Q, CK, CL,
      hR, hklo, hLh, hUh, hCr, hLp, hUp, hLp1, hUp1, hδeq, hδ, hQ, hCK, hCL,
      hcut1, hcut2, hmassS, hmassH, hmassM, D, E, V, c, dc, r, h0, p, p1, q, σ,
      hDj, hEj, hVj, hcj, hdcj, hrj, hhj, hpj, hp1j, hqj, hσj, hdata,
      hRop, hppos, S, H, M, hS, hH, hM, hnorm, hforms, hHzero,
      u, hu, hufp, hubounds, hutail, huamplitude, hufamilyUnique,
      ce, Ce, hceEq, hce, hCe, ξ, ξp, ψ, ψp,
      hξj, hξpj, hψj, hψpj, hNormalizedJoint, hmode⟩ :=
    SourceCoupledModeFamily.exists_actual_source_coupled_mode_family J hJ
  have hpoint (β : J) (y : Iic (-R)) := (hdata β).2.2.2.2.2.2 y
  have hpositive (β : J) (y : Iic (-R)) := (hpoint β y).2.2.2.1
  have hcoeff (β : J) (y : Iic (-R)) := (hpoint β y).2.2.1
  have hPhysical (β : J) (y : Iic (-R)) :
      V β y = (interfaceOrbit β.val).2 y.val ^ 2 + (β.val : ℝ) *
        (3 * (interfaceOrbit β.val).1 y.val ^ 2 - 1) ∧
      c β y = 2 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val ∧
      dc β y = 4 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val ∧
      r β y = 2 * (interfaceOrbit β.val).1 y.val ^ 2 :=
    ⟨(hcoeff β y).1, (hcoeff β y).2.1,
      (hcoeff β y).2.2.1, (hcoeff β y).2.2.2.1⟩
  refine ⟨R, zero_lt_one.trans_le hR, ce, hce, Ce, hCe, ?_⟩
  intro Y hRY
  let yY : Iic (-R) := ⟨-Y, neg_le_neg hRY⟩
  let ell : J → (Fin 4 → ℝ) := fun β =>
    ![1, ψ β yY / ξ β yY, ξp β yY / ξ β yY, ψp β yY / ξ β yY]
  have hEll : Continuous ell :=
    hNormalizedJoint.comp (continuous_id.prodMk continuous_const)
  refine ⟨ell, hEll, ?_⟩
  intro β
  obtain ⟨U, hU, _hUUnique⟩ :=
    GlobalAdmissibleModeExtension.existsUnique_global_admissible_extension_of_actual_mode
      β.val R (D β) (ξ β) (ξp β) (ψ β) (ψp β) (V β) (c β) (dc β) (r β)
      (hPhysical β) (hmode β).1 (fun y => (hpositive β y).1)
      (hdata β).2.2.2.1 (hmode β).2.1 (hmode β).2.2.2.1 (hmode β).2.2.2.2.1
  have hUtail := hU.2.2.2.2
  let Mref : ℝ → ℝ := fun y => rpow |y| ((sqrt (β.val : ℝ) - 1) / 2) *
    exp (-sqrt (β.val : ℝ) * y ^ 2 / 2)
  have hNonzero : U.1 (-Y) ≠ 0 := by
    rw [(hUtail yY).1]
    exact ((hmode β).2.2.2.2.2 yY).2.1.ne'
  have hComplete : ∀ W : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceJacobiSolution β.val W →
      (∃ A : ℝ, Tendsto (fun y => W.1 y / Mref y) atBot (𝓝 A)) →
      Tendsto W.2 atBot (𝓝 0) → Tendsto (deriv W.2) atBot (𝓝 0) →
      ∃ a : ℝ,
        (![W.1 (-Y), W.2 (-Y), deriv W.1 (-Y), deriv W.2 (-Y)] : Fin 4 → ℝ) =
          a • (![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)] : Fin 4 → ℝ) := by
    intro W hW hWN hWP hWPP
    obtain ⟨A, hA⟩ := hWN
    have hξform (y : Iic (-R)) : ξ β y = D β y *
        (1 + exp (-δ * y.val ^ 2) * S β (u β) (Set.projIci R (-y.val))) := by
      have ht := ((hmode β).2.2.2.2.2 y).2.2.1
      exact ((div_eq_iff ((hpositive β y).1.ne')).mp ht).trans (mul_comm _ _)
    have hRaw :=
      LeftlineGlobalRawSourceProportionalityV1.global_raw_positions_and_jets_proportional_of_actual_source_data
        (Q := Q) hRop hklo (hdata β).1 (by norm_num : (0 : ℝ) < 10 / 21)
        (div_nonneg (mul_nonneg hUh.le hUp.le) (by norm_num)) hCr.le hδ hCK.le
        hcut1 hcut2 (D β) (E β) (V β) (c β) (dc β) (r β) (h0 β) (p β) (p1 β) (q β) (σ β)
        (fun y => (hpoint β y).1) (hdata β).2.2.2.1
        (fun y => (hpoint β y).2.2.2.2.1.1)
        (fun y => (hpositive β y).2.1) (hppos β)
        (hdata β).2.1 (hdata β).2.2.1
        (fun y => (hpositive β y).2.2.2.2.2.2.2.1)
        (fun y => (hpoint β y).2.2.2.2.2.1.2.2)
        (fun y => (hcoeff β y).2.2.2.2.1.symm)
        (fun y => (hpoint β y).2.2.2.2.2.2.1.1)
        (fun y => (hpoint β y).2.2.2.2.2.2.1.2)
        (fun y => (hcoeff β y).2.2.2.2.2.1)
        (fun y => (hcoeff β y).2.2.2.2.2.2)
        (fun y => (hpoint β y).2.2.2.2.2.2.2.2.2.1)
        (fun y => (hpoint β y).2.2.2.2.2.2.2.2.2.2.1)
        (fun x t hx ht => ((hdata β).2.2.2.2.2.1 x t hx ht).2.1.trans
          ((hdata β).2.2.2.2.2.1 x t hx ht).2.2)
        (H β) (S β) (M β) (hnorm β).2.1 (hnorm β).1 (hnorm β).2.2
        (fun F z => (hforms β F z).1) (fun F z => (hforms β F z).2.1)
        (fun F z => (hforms β F z).2.2)
        (u β) (hufp β) (ξ β) (ξp β) (ψ β) (ψp β) hξform
        (fun y => ((hmode β).2.2.2.2.2 y).2.2.2.1)
        (fun y => ((hmode β).1 y).1) (fun y => ((hmode β).1 y).2.1)
        β.val rfl (hPhysical β) W hW hA hWP hWPP
    have ht := hRaw yY
    have huY := hUtail yY
    refine ⟨A, ?_⟩
    ext i
    fin_cases i
    · simpa [yY, huY.1] using ht.1
    · simpa [yY, huY.2.1] using ht.2.1
    · simpa [yY, huY.2.2.1] using ht.2.2.1
    · simpa [yY, huY.2.2.2] using ht.2.2.2
  have hSpan := LeftlineActualGlobalModeCauchyLineV1.actual_raw_data_eq_normalized_mode_span
    β.val Y Mref U hU.1 1 hU.2.1 hU.2.2.1 hU.2.2.2.1 hNonzero hComplete
  have hEllU : (![1, U.2 (-Y) / U.1 (-Y), deriv U.1 (-Y) / U.1 (-Y),
      deriv U.2 (-Y) / U.1 (-Y)] : Fin 4 → ℝ) = ell β := by
    have ht := hUtail yY
    simp only [ell, ← ht.1, ← ht.2.1, ← ht.2.2.1, ← ht.2.2.2]
    rfl
  have hLine : ell β 0 = 1 ∧
      {z | ∃ W : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β.val W ∧
        (∃ A : ℝ, Tendsto (fun y : ℝ => W.1 y /
          (rpow |y| ((sqrt (β.val : ℝ) - 1) / 2) * exp (-sqrt (β.val : ℝ) * y ^ 2 / 2)))
          atBot (𝓝 A)) ∧ Tendsto W.2 atBot (𝓝 0) ∧ Tendsto (deriv W.2) atBot (𝓝 0) ∧
        z = ![W.1 (-Y), W.2 (-Y), deriv W.1 (-Y), deriv W.2 (-Y)]} =
          (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ∧
      Module.finrank ℝ (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ))) = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hEllU] using hSpan.1
    · simpa only [Mref, hEllU] using hSpan.2.1
    · rw [← hEllU]
      exact hSpan.2.2
  refine ⟨hLine.1, hLine.2.1, hLine.2.2, ?_, ?_, ?_⟩
  · change |ψ β yY / ξ β yY| ≤ Ce * exp (-ce * Y ^ 2)
    have ht := ((hmode β).2.2.2.2.2 yY).2.2.2.2.1
    have hle : |ψ β yY / ξ β yY| ≤ |ψ β yY / ξ β yY| + |ψp β yY / ξ β yY| :=
      le_add_of_nonneg_right (abs_nonneg _)
    simpa only [yY, neg_sq] using hle.trans ht
  · change |ξp β yY / ξ β yY -
      (sqrt (β.val : ℝ) * Y - (sqrt (β.val : ℝ) - 1) / (2 * Y))| ≤ Ce / Y ^ 3
    simpa only [yY, neg_neg, div_div] using ((hmode β).2.2.2.2.2 yY).2.2.2.2.2
  · change |ψp β yY / ξ β yY| ≤ Ce * exp (-ce * Y ^ 2)
    have ht := ((hmode β).2.2.2.2.2 yY).2.2.2.2.1
    have hle : |ψp β yY / ξ β yY| ≤ |ψ β yY / ξ β yY| + |ψp β yY / ξ β yY| :=
      le_add_of_nonneg_left (abs_nonneg _)
    simpa only [yY, neg_sq] using hle.trans ht

end GiantVortex.Internal

end
