module

public import GiantVortex.FiniteWeberBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Endpoint coefficient identities for a unit-Wronskian scalar frame. -/

public section
namespace GiantVortex.FiniteWeberBasis

/-- Position and velocity determine the two coefficients by Wronskians. -/
theorem coefficients_eq_wronskians {a b d dp g gp F Fp : ℝ}
    (hW : d * gp - dp * g = 1)
    (hF : F = a * d + b * g) (hFp : Fp = a * dp + b * gp) :
    a = F * gp - Fp * g ∧ b = d * Fp - dp * F := by
  rw [hF, hFp]
  constructor <;> nlinarith only [congrArg (fun z => a * z) hW, congrArg (fun z => b * z) hW]

/-- The same Robin condition makes the initial vectors collinear. -/
theorem wronskian_eq_zero_of_robin {G Gp g gp v vp : ℝ}
    (hG : G ≠ 0) (hg : gp * G = g * Gp) (hv : vp * G = v * Gp) :
    g * vp - gp * v = 0 := by
  have h : (g * vp - gp * v) * G = 0 := by
    nlinarith only [congrArg (fun z => g * z) hv, congrArg (fun z => v * z) hg]
  exact (mul_eq_zero.mp h).resolve_right hG

/-- The Robin relation and unit Wronskian fix the initial growing jet. -/
theorem same_jets_of_robin_and_wronskian {d dp g gp v vp G Gp : ℝ}
    (hG : G ≠ 0) (hg : gp * G = g * Gp) (hv : vp * G = v * Gp)
    (hWg : d * gp - dp * g = 1) (hWv : d * vp - dp * v = 1) :
    g = v ∧ gp = vp := by
  simpa only [wronskian_eq_zero_of_robin hG hg hv, hWg, zero_mul, one_mul, zero_add]
    using initial_reconstruction (F := g) (Fp := gp) hWv

end GiantVortex.FiniteWeberBasis
end
