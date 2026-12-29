module

public import GiantVortex.Frozen.CoreClearingOutV1
import GiantVortex.RadialMagneticJetBounds
import GiantVortex.RadialBoundedCouplingEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-distance specialization of the sharp magnetic remainder, followed by
multiplication and differentiation of the literal outward magnetic profile. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

theorem fixed_window_magnetic_v1 :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        |U.2 (R - L) - (1 - (R - L) ^ 2 / R ^ 2)| ≤
          C * Real.exp (-c * L ^ 2) / (R * (1 + L)) ∧
        |-(deriv U.2 (R - L)) - 2 * (R - L) / R ^ 2| ≤
          C * Real.exp (-c * L ^ 2) / R ∧
        |Γ (-L) - b * L| ≤ C * (L ^ 2 / R + Real.exp (-c * L ^ 2) / (1 + L)) ∧
        |deriv Γ (-L) + b| ≤ C * (L / R + Real.exp (-c * L ^ 2)) := by
  intro J hJ hJord
  obtain ⟨L0, hL0, c, hc, C, hC, hcore⟩ := core_clearing_out J hJ hJord
  obtain ⟨N0, hN0, hbounds⟩ := hcore ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := fun β hβ => (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  let K : ℝ := 1 / cR
  have hK : 0 < K := one_div_pos.mpr hcR
  let D : ℝ := C + 8 * K + 6 * K * C + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; nlinarith only [hK, mul_pos hK hC]
  have h2K : 2 * K ≤ D := by dsimp [D]; nlinarith only [hC, hK, mul_pos hK hC]
  have h2KC : 2 * K * C ≤ D := by dsimp [D]; nlinarith only [hC, hK, mul_pos hK hC]
  have h8K : 8 * K ≤ D := by dsimp [D]; nlinarith only [hC, hK, mul_pos hK hC]
  have h6KC : 6 * K * C ≤ D := by dsimp [D]; nlinarith only [hC, hK, mul_pos hK hC]
  refine ⟨L0, hL0, c, hc, D, hD, ?_⟩
  intro L hL0L
  have hL : 0 < L := hL0.trans_le hL0L
  let T : ℝ := max 2 (max (2 * L) (L ^ 2))
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T ^ 2 / cR)
  refine ⟨max N0 N1, by omega, ?_⟩
  intro β hβ n hn U hU hmin
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN0.trans hn0
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T ≤ R := (sq_le_sq₀ hT.le hR.1.le).mp (by nlinarith only [hprod,hscale])
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hTR
  have hRL : 2 * L ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hTR)
  have hRLsq : L ^ 2 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hTR)
  have hLpow : L ≤ R ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt hL.le hR.1.le).mpr hRLsq
  have hu : 0 < R - L := by linarith only [hRL,hL]
  have hdata := hbounds β hβ n hn0 U hU hmin L ⟨hL0L,hLpow⟩
  rcases hdata with ⟨_, hq0, hq, hqd, _⟩
  have hscaleN : (n : ℝ) ≤ K * R ^ 2 := by
    calc
      (n : ℝ) ≤ R ^ 2 / cR := (le_div_iff₀ hcR).mpr (by nlinarith only [hscale])
      _ = K * R ^ 2 := by dsimp [K]; ring
  have ha := (RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin).1
  have hda := (ha.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu)
  let E : ℝ := Real.exp (-c * L ^ 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg L))
  have hjets := RadialCore.magnetic_jets_of_sharp_remainder ha (Nat.cast_nonneg n)
    (by linarith only [hR2] : 1 ≤ R) hL.le (by linarith only [hRL]) hscaleN hC.le hE hE1
    (hU.2.2.2.1 (R - L) hu).2 hq0 hq hqd
  have hcoeff : C * E ≤ D * E := mul_le_mul_of_nonneg_right hCD hE
  have hqD : |U.2 (R - L) - (1 - (R - L) ^ 2 / R ^ 2)| ≤ D * E / (R * (1 + L)) := by
    rw [abs_of_nonneg hq0]
    exact hq.trans (div_le_div_of_nonneg_right hcoeff (by positivity))
  have hqdD : |-deriv U.2 (R - L) - 2 * (R - L) / R ^ 2| ≤ D * E / R := by
    rw [show -deriv U.2 (R - L) - 2 * (R - L) / R ^ 2 = -(deriv U.2 (R - L) + 2 * (R - L) / R ^ 2) by ring, abs_neg, ← RadialCore.deriv_magnetic_remainder hda]
    exact hqd.trans (div_le_div_of_nonneg_right hcoeff hR.1.le)
  have hv : |(n : ℝ) / (R - L) * U.2 (R - L) - (2 * (n : ℝ) / R ^ 2) * L| ≤ D * (L ^ 2 / R + E / (1 + L)) := by
    apply hjets.1.trans
    have h1 := mul_le_mul_of_nonneg_right h2K (div_nonneg (sq_nonneg L) hR.1.le)
    have h2 := mul_le_mul_of_nonneg_right h2KC (div_nonneg hE (by positivity : 0 ≤ 1 + L))
    convert add_le_add h1 h2 using 1 <;> ring
  have hd : |deriv (fun η => (n : ℝ) / (R - η) * U.2 (R - η)) L - 2 * (n : ℝ) / R ^ 2| ≤ D * (L / R + E) := by
    apply hjets.2.1.trans
    have h1 := mul_le_mul_of_nonneg_right h8K (div_nonneg hL.le hR.1.le)
    have h2 := mul_le_mul_of_nonneg_right h6KC hE
    convert add_le_add h1 h2 using 1; ring
  have hreflect : deriv (fun y => (n : ℝ) / (R + y) * U.2 (R + y)) (-L) = -deriv (fun η => (n : ℝ) / (R - η) * U.2 (R - η)) L := by
    rw [deriv_comp_const_add (fun r => (n : ℝ) / r * U.2 r), deriv_comp_const_sub (fun r => (n : ℝ) / r * U.2 r), neg_neg]
    rfl
  have hdout : |deriv (fun y => (n : ℝ) / (R + y) * U.2 (R + y)) (-L) + 2 * (n : ℝ) / R ^ 2| ≤ D * (L / R + E) := by
    rw [hreflect, show -deriv (fun η => (n : ℝ) / (R - η) * U.2 (R - η)) L + 2 * (n : ℝ) / R ^ 2 = -(deriv (fun η => (n : ℝ) / (R - η) * U.2 (R - η)) L - 2 * (n : ℝ) / R ^ 2) by ring, abs_neg]
    exact hd
  dsimp only
  exact ⟨hqD,hqdD,by simpa only [← sub_eq_add_neg] using hv,hdout⟩

end GiantVortex.Internal
end
