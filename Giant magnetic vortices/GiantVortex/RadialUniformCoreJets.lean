module

public import GiantVortex.RadialUniformScalarJetBounds
public import GiantVortex.RadialJointCoreJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform joint clearing-out estimates for every actual radial minimizer. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_core_jet_bounds_le (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ c > 0, ∃ C > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ η ∈ Icc L (R / 4),
          Φ η + |deriv Φ η| / (1 + η) ≤ C * Real.exp (-c * η ^ 2) ∧
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R ∧
          |Γ η - (2 * (n : ℝ) / R ^ 2) * η| ≤ C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ∧
          |deriv Γ η - 2 * (n : ℝ) / R ^ 2| ≤ C * (η / R + Real.exp (-c * η ^ 2)) ∧
          |deriv (deriv Γ) η| ≤ C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) := by
  obtain ⟨Ls, hLs, cs, hcs, S, hS, Ns, hNs, hscalar⟩ := exists_uniform_scalar_jet_bounds_le b hb B hB
  obtain ⟨Lq, hLq, cq, hcq, Q, hQ, Nq, hNq, hsharp⟩ := exists_uniform_sharp_magnetic_bounds_le b hb B hB
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  let L : ℝ := max Ls Lq
  have hL1 : 1 ≤ L := hLs.trans (le_max_left _ _)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let c : ℝ := min cs cq
  have hc : 0 < c := lt_min hcs hcq
  let K : ℝ := cR⁻¹
  have hK : 0 < K := inv_pos.mpr hcR
  obtain ⟨C, hC, hpoint⟩ := exists_common_core_jet_constant K S Q hK.le hS.le hQ.le
  refine ⟨L, hL, c, hc, C, hC, max Ns Nq, hNs.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  dsimp only
  intro η hη
  have hnS : Ns ≤ n := (le_max_left _ _).trans hn
  have hnq : Nq ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  have hβ : 0 < β := hb.trans_le hβb
  have hη1 : 1 ≤ η := hL1.trans hη.1
  have hη0 : 0 ≤ η := zero_le_one.trans hη1
  have hR1 : 1 ≤ R := by linarith only [hη1,hη.2]
  have hhalf : η ≤ R / 2 := by linarith only [hη.2,hR]
  have hu : 0 < R - η := by linarith only [hR,hhalf]
  have hw : 0 < 1 + η := by linarith only [hη0]
  have hl := hlower n hn2 β hβ hβB U hU hmin R hR hE
  have hscale : (n : ℝ) ≤ K * R ^ 2 := by
    have h : (n : ℝ) ≤ R ^ 2 / cR := (le_div_iff₀ hcR).mpr (by simpa only [mul_comm] using hl)
    simpa only [K, div_eq_mul_inv, mul_comm] using h
  have he : 0 ≤ Real.exp (-c * η ^ 2) := (Real.exp_pos _).le
  have he1 : Real.exp (-c * η ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg η))
  have hes : Real.exp (-cs * η ^ 2) ≤ Real.exp (-c * η ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left cs cq) (sq_nonneg η)
    dsimp [c]
    linarith only [h]
  have heq : Real.exp (-cq * η ^ 2) ≤ Real.exp (-c * η ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right cs cq) (sq_nonneg η)
    dsimp [c]
    linarith only [h]
  have hs := hscalar n hnS β hβb hβB U hU hmin R hR hE η
    ⟨(le_max_left Ls Lq).trans hη.1, hη.2⟩
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hes hS.le)
  obtain ⟨hq0, hq, hd⟩ := (hsharp n hnq β hβb hβB U hU hmin R hR hE).2 η
    ⟨(le_max_right Ls Lq).trans hη.1, hhalf⟩
  have hq' := hq.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heq hQ.le) (mul_pos hR hw).le)
  have hd' := hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heq hQ.le) hR.le)
  obtain ⟨_hφ, ha, heqs⟩ := RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin
  exact hpoint U.1 U.2 (n : ℝ) R η (Real.exp (-c * η ^ 2)) ha (Nat.cast_nonneg n)
    hR1 hη0 hhalf hscale he he1 (hU.2.2.2.1 _ hu).1 (hU.2.2.2.1 _ hu).2
    (heqs _ hu).2 hs' hq0 hq' hd'

end GiantVortex.RadialCore
end
