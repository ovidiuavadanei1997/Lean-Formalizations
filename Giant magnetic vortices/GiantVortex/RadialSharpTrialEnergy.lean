module

public import GiantVortex.RadialTrialEnergyBounds
public import GiantVortex.RadialLeadingRadius
import Mathlib.Tactic.Linarith

/-! The sharp trial comparison at the manuscript's literal reference radius. -/

public section
namespace GiantVortex.RadialTrial

theorem exists_uniform_sharp_energy_upper_bound (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) : ∃ C > 0,
    ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
      radialEnergy n β U ≤ Real.sqrt β * (n : ℝ) + C * Real.sqrt (n : ℝ) := by
  obtain ⟨D, hD, hbound⟩ := exists_scalar_deriv_bound
  let K : ℝ := Real.sqrt (2 / Real.sqrt b)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨(D ^ 2 + B / 2) * K + D ^ 2 + B / 4 + 1, by positivity, ?_⟩
  intro n hn β hbβ hβB U hmin
  have hβ : 0 < β := hb.trans_le hbβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hn1
    simpa only [Real.sqrt_one] using h
  let R : ℝ := Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
  have hR : 0 < R := RadialLocalization.reference_radius_pos hβ hnpos
  have hRbound : R ≤ K * Real.sqrt (n : ℝ) :=
    RadialLocalization.reference_radius_le hb hbβ hnpos.le
  have hmain := RadialLocalization.reference_energy_eq hβ hnpos
    (RadialLocalization.reference_radius_sq hβ hnpos.le)
  have htotal := (hmin (scalar R, magnetic R) (admissible_trial n β hR)).trans
    (trial_energy_le n hβ.le hR hD.le (hbound R))
  have hrem1 : (D ^ 2 + β / 2) * R ≤
      (D ^ 2 + B / 2) * (K * Real.sqrt (n : ℝ)) :=
    mul_le_mul (by linarith only [hβB]) hRbound hR.le (by positivity)
  have hrem2 : D ^ 2 + β / 4 ≤ (D ^ 2 + B / 4) * Real.sqrt (n : ℝ) := by
    calc
      D ^ 2 + β / 4 ≤ D ^ 2 + B / 4 := by linarith only [hβB]
      _ ≤ (D ^ 2 + B / 4) * Real.sqrt (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hs1
  change (n : ℝ) ^ 2 / R ^ 2 + β / 4 * R ^ 2 = Real.sqrt β * (n : ℝ) at hmain
  nlinarith only [htotal, hmain, hrem1, hrem2, hs]

end GiantVortex.RadialTrial
end
