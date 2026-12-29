module

public import GiantVortex.PhysicalWronskianGaussianBound
public import GiantVortex.ReflectedFrobeniusConstruction
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer of the physical Wronskian bound to arbitrary characterized regular frames. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem physical_scalar_endpoint_bound
    {n : ℕ} {β R K T δ α : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R) (hscale : (n : ℝ) ≤ 2 * R ^ 2)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hKT : K < T) (hTR : T < R) (hT : 1 ≤ T) (ht : 1 ≤ R - T)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hsmall : ∀ r ∈ Ioc 0 (R - T), |U.1 r| ≤ δ)
    (D E : C(Ico K R, ℝ))
    (hpos : ∀ x : Ico K R, 0 < D x)
    (hratio : ∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
      D y / D x ≤ Real.exp (-α * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)))
    (hvalue : ∀ x : Ico K R, D x = RadialFrobenius.normalizedValueMap n
      (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4)) K R x)
    (hjet : ∀ x : Ico K R, E x = RadialFrobenius.normalizedJetMap n
      (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4)) K R x) :
    let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * U.1 (R - η)
    |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
      (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤
        (16 / α) * R ^ 9 * δ ^ 2 := by
  intro Ψ
  let b := RadialFrobenius.branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
    ((n : ℝ) ^ 2 / (4 * R ^ 4))
  have hdpos : 0 < b (R - T) / b (R - K) := by
    simpa only [hvalue, RadialFrobenius.normalizedValueMap, ContinuousMap.coe_mk] using
      hpos ⟨T, hKT.le, hTR⟩
  have hrad : ∀ r ∈ Ioc 0 (R - T),
      0 ≤ b r / b (R - K) ∧
      (b r / b (R - K)) / (b (R - T) / b (R - K)) ≤
        Real.exp (-α * ((R - r) ^ 2 - (R - (R - T)) ^ 2)) := by
    intro r hr
    have hTx : T ≤ R - r := by linarith only [hr.2]
    simpa only [hvalue, RadialFrobenius.normalizedValueMap, ContinuousMap.coe_mk,
      sub_sub_cancel] using
      And.intro (hpos ⟨R - r, hKT.le.trans hTx, sub_lt_self R hr.1⟩).le
        (hratio ⟨T, hKT.le, hTR⟩ ⟨R - r, hKT.le.trans hTx, sub_lt_self R hr.1⟩ hTx)
  have hW := physical_wronskian_bound_of_gaussian_ratio hn hβ hβ4 hU hmin hR hscale hE
    ht (by simpa only [sub_sub_cancel] using hT) hδ hδ1 hα hsmall hdpos hrad
  have hderiv : deriv Ψ T = -deriv (fun s => Real.sqrt s * U.1 s) (R - T) :=
    deriv_comp_const_sub (fun s => Real.sqrt s * U.1 s) R T
  have hnum : Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩ =
      (deriv (fun s => Real.sqrt s * U.1 s) (R - T) * b (R - T) -
        (Real.sqrt (R - T) * U.1 (R - T)) * deriv b (R - T)) / b (R - K) := by
    simp only [hderiv, hjet, hvalue, RadialFrobenius.normalizedValueMap,
      RadialFrobenius.normalizedJetMap, ContinuousMap.coe_mk, Ψ, b]
    ring
  have hW' : |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| ≤
      (16 / α * R ^ 9 * δ ^ 2) * D ⟨T, hKT.le, hTR⟩ := by
    rw [hnum]
    simpa only [hvalue, RadialFrobenius.normalizedValueMap, ContinuousMap.coe_mk,
      b, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hW
  have hden : D ⟨T, hKT.le, hTR⟩ ≤
      |D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩| :=
    (le_abs_self _).trans (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr (by linarith only [hT])) (abs_nonneg _)))
  exact (div_le_iff₀ ((hpos ⟨T, hKT.le, hTR⟩).trans_le hden)).mpr
    (hW'.trans (mul_le_mul_of_nonneg_left hden
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hα.le)
        (pow_nonneg (by linarith only [hR]) 9)) (sq_nonneg δ))))

end GiantVortex.RadialCore
end
