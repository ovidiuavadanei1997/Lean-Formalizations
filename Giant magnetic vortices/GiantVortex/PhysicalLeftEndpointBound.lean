module

public import GiantVortex.PhysicalUniformTaylorRemainder
public import GiantVortex.ProjectedTaylorBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Conditional assembly of the endpoint estimate from one supplied trace
family. The corollary constructs and consumes this entire family internally. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem left_endpoint_bound_of_trace_family
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (K c₀ : ℝ) (hc₀ : 0 < c₀) (F dF : J → ℝ → (Fin 4 → ℝ))
    (S : J → Set (Fin 4 → ℝ)) :
    let a : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
    let I : J → Set ℝ := fun β => {C | |C - a β| ≤ c₀ * a β}
    (∀ β : J, ∀ C ∈ I β, HasDerivWithinAt (F β) (dF β C) (I β) C) →
    ContinuousOn (fun t : J × ℝ => dF t.1 t.2) {t | t.2 ∈ I t.1} →
    (∀ β : J, F β (a β) =
      ![(interfaceOrbit β.val).1 (-K), (interfaceOrbit β.val).2 (-K),
        deriv (interfaceOrbit β.val).1 (-K), deriv (interfaceOrbit β.val).2 (-K)]) →
    (∀ β : J, Set.range (fun t : ℝ => t • dF β (a β)) = S β) →
    (∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
        ∀ hmin : (∀ V, RadialAdmissible n β.val V →
          radialEnergy n β.val U ≤ radialEnergy n β.val V),
          let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
          let Φ : ℝ → ℝ := fun y => U.1 (R + y)
          let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
          U.1 (R - K) ∈ I β ∧
            ‖(![Φ (-K), Γ (-K), deriv Φ (-K), deriv Γ (-K)] : Fin 4 → ℝ) -
              F β (U.1 (R - K))‖ ≤ D / R) →
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ,
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
          ∀ hmin : (∀ V, RadialAdmissible n β.val V →
            radialEnergy n β.val U ≤ radialEnergy n β.val V),
            let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
            let Φ : ℝ → ℝ := fun y => U.1 (R + y)
            let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let Cminus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
              Φ (-K) - (interfaceOrbit β.val).1 (-K),
              Γ (-K) - (interfaceOrbit β.val).2 (-K),
              deriv Φ (-K) - deriv (interfaceOrbit β.val).1 (-K),
              deriv Γ (-K) - deriv (interfaceOrbit β.val).2 (-K)]
            Metric.infDist Cminus ((WithLp.toLp 2) '' S β) ≤
              C / R + ε n * ‖Cminus‖ := by
  intro a I hderiv hjoint hphase hline happ
  obtain ⟨D, hD, Na, hNa, happ⟩ := happ
  obtain ⟨ε, hε, hεlim, Nt, hNt, hTaylor⟩ :=
    exists_uniform_physical_taylor_remainder J hJ K c₀ hc₀ F dF hderiv hjoint
  let T : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap
  have hC : 0 < ‖T‖ * D + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg T) hD.le) zero_lt_one
  have hscaled : Tendsto (fun n => ‖T‖ * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hεlim.const_mul ‖T‖
  refine ⟨‖T‖ * D + 1, hC, fun n => ‖T‖ * ε n,
    fun n => mul_nonneg (norm_nonneg T) (hε n), hscaled,
    max Na Nt, hNa.trans (le_max_left _ _), ?_⟩
  intro β n hn U hU hmin R Φ Γ Cminus
  obtain ⟨hmember, hphysical⟩ := happ β n ((le_max_left _ _).trans hn) U hU hmin
  have ht := hTaylor β n ((le_max_right _ _).trans hn) U hU hmin hmember
  let z : Fin 4 → ℝ := ![Φ (-K), Γ (-K), deriv Φ (-K), deriv Γ (-K)] - F β (a β)
  have hz : ‖z - (F β (U.1 (R - K)) - F β (a β))‖ ≤ D / R := by
    simpa only [z, sub_sub_sub_cancel_right] using hphysical
  have hCminus : Cminus = T z := by
    apply congrArg (WithLp.toLp 2)
    dsimp only [z]
    rw [hphase β]
    ext i
    fin_cases i <;> rfl
  have hcoord : |U.1 (R - K) - a β| ≤ ‖T z‖ := by
    simpa only [← hCminus, Cminus, PiLp.toLp_apply, Matrix.cons_val_zero,
      Real.norm_eq_abs, Φ, a, sub_eq_add_neg] using
      (PiLp.norm_apply_le (T z) (0 : Fin 4))
  have htan : (U.1 (R - K) - a β) • dF β (a β) ∈ S β :=
    (hline β) ▸ Set.mem_range_self (U.1 (R - K) - a β)
  have hp := projected_taylor_bound T (S β) z (F β (a β)) (F β (U.1 (R - K)))
    (dF β (a β)) (U.1 (R - K) - a β) (D / R) (ε n)
    (hε n) htan hz ht hcoord
  have hR : 0 < R :=
    ((radialMagneticRadius_characterization (hNa.trans ((le_max_left _ _).trans hn))
      β.val.property.1 hU hmin R).mpr rfl).1
  have hconst : ‖T‖ * (D / R) ≤ (‖T‖ * D + 1) / R := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
      (show ‖T‖ * D ≤ ‖T‖ * D + 1 from le_add_of_nonneg_right zero_le_one) hR.le
  have hfinish := hp.trans (add_le_add hconst (le_refl ((‖T‖ * ε n) * ‖T z‖)))
  have hT : (T : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 := rfl
  simpa only [← hCminus, hT] using hfinish

end GiantVortex.NonlinearLeft
end
