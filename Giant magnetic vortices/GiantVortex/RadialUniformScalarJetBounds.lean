module

public import GiantVortex.RadialSharpMagneticBounds
public import GiantVortex.RadialBoundedCouplingGaussian
public import GiantVortex.RadialScalarJetFromODE
public import GiantVortex.CoreMagneticLinearBound
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform scalar Gaussian derivative bounds for full radial minimizers.
The Langer envelope, radial equation, scalar cap and magnetic coefficient bound
are all discharged from the full minimum inequality and the magnetic radius expansion. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_scalar_jet_bounds_le (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ S : ℝ, 0 < S ∧
      ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        ∀ η ∈ Icc L (R / 4),
          U.1 (R - η) + |deriv (fun t => U.1 (R - t)) η| / (1 + η) ≤
            S * Real.exp (-c * η ^ 2) := by
  obtain ⟨cR, hcR, CR, hCR, NR, hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨Lq, hLq, cq, hcq, Cq, hCq, Nq, hNq, hsharp⟩ := exists_uniform_sharp_magnetic_bounds_le b hb B hB
  let LG : ℝ := CR * (B + 4)
  let L : ℝ := max 1 (max Lq LG)
  let κ : ℝ := 1 / (4 * CR)
  let A : ℝ := Real.exp (κ * LG ^ 2)
  let K : ℝ := cR⁻¹
  let G : ℝ := 2 * K * (2 + Cq)
  let S : ℝ := (8 + 8 * (G ^ 2 + B + 1)) * A
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLqL : Lq ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLGL : LG ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hκ : 0 < κ := one_div_pos.mpr (mul_pos (by norm_num) hCR)
  have hA : 0 < A := Real.exp_pos _
  have hG : 0 < G := by dsimp [G, K]; positivity
  have hS : 0 < S := mul_pos (by nlinarith only [sq_nonneg G, hB]) hA
  refine ⟨L, hL1, κ, hκ, S, hS, max Nq NR, hNq.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE η hη
  have hnq : Nq ≤ n := (le_max_left _ _).trans hn
  have hnR : NR ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  have hβ : 0 < β := hb.trans_le hβb
  have hR4 : 4 ≤ R := by linarith only [hL1, hη.1, hη.2]
  have hscale := hcoarse n hnR β hβb hβB U hU hmin R hR hE
  have hnscale : (n : ℝ) ≤ K * R ^ 2 := by
    calc
      (n : ℝ) ≤ R ^ 2 / cR := (le_div_iff₀ hcR).mpr (by simpa only [mul_comm] using hscale.1)
      _ = K * R ^ 2 := by dsimp [K]; ring
  have hsharpR := (hsharp n hnq β hβb hβB U hU hmin R hR hE).2
  have hGamma : ∀ r ∈ Icc (R / 2) (R - L),
      |(n : ℝ) / r * U.2 r| ≤ G * (1 + (R - r)) := by
    intro r hr
    have hr0 : 0 < r := (half_pos hR).trans_le hr.1
    have ht : R - r ∈ Icc Lq (R / 2) := ⟨by linarith only [hLqL, hr.2], by linarith only [hr.1]⟩
    obtain ⟨hq0, hq, _hd⟩ := hsharpR (R - r) ht
    rw [show R - (R - r) = r by ring] at hq0 hq
    have ht0 : 0 ≤ R - r := hLq.le.trans ht.1
    have hOne : 0 < 1 + (R - r) := by linarith only [ht0]
    have he : Real.exp (-cq * (R - r) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hcq.le (sq_nonneg (R - r))])
    have hprod := (le_div_iff₀ (mul_pos hR hOne)).mp hq
    have hnon := mul_nonneg (mul_nonneg hR.le hq0) ht0
    have heC := mul_le_mul_of_nonneg_left he hCq.le
    have hscaled : R * (U.2 r - (1 - r ^ 2 / R ^ 2)) ≤ Cq := by
      nlinarith only [hprod, hnon, heC]
    exact magnetic_linear_bound_of_scaled_remainder (Nat.cast_nonneg n) hR hr0
      (by linarith only [hr.1]) (by linarith only [hr.2, hL1])
      (hU.2.2.2.1 r hr0).2 hCq.le hnscale hscaled
  have hGauss : ∀ r : ℝ, 0 < r → L ≤ R - r →
      Real.sqrt r * U.1 r ≤ A * Real.sqrt R * Real.exp (-κ * (R - r) ^ 2) := by
    intro r hr hfar
    have h := langer_gaussian_of_minimum_le hn2 hβ hβB hU hmin hCR
      (by linarith only [hR4]) hscale.2 hE r hr (hLGL.trans hfar)
    simpa only [A, κ, LG, mul_assoc, mul_left_comm, mul_comm] using h
  have hclass := RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin
  have hcap : ∀ r : ℝ, 0 < r → 0 ≤ U.1 r ∧ U.1 r ≤ 1 :=
    fun r hr => ⟨(hU.2.2.2.1 r hr).1, RadialCap.scalar_le_one_of_minimum hβ hU hmin r hr⟩
  have hjet := scalar_jet_of_radial_equation hclass.1 hR4 hL1 hA.le hκ.le hG.le hβ.le hβB
    hcap (fun r hr => (hclass.2.2 r hr).1) hGauss hGamma hη
  rw [deriv_comp_const_sub, abs_neg]
  have habs := le_abs_self (U.1 (R - η))
  dsimp [S] at ⊢
  linarith only [habs, hjet]

end GiantVortex.RadialCore
end
