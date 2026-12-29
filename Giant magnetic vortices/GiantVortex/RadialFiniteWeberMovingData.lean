module

public import GiantVortex.Frozen.CoarseRadiusLocalizationV1
public import GiantVortex.Frozen.CoreClearingOutV1
public import GiantVortex.RadialRadiusThreshold
public import GiantVortex.RadialFiniteWeberMovingDataThresholds
public import GiantVortex.RadialFiniteWeberMovingDataBounds
public import GiantVortex.RadialFiniteWeberGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

/-- The actual moving profiles satisfy the coarse scaled bounds needed for the
finite Weber symbol. The constants precede both the window exponent and cutoff. -/
theorem exists_uniform_moving_data :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          L < T ∧ T < R ∧ ∀ η ∈ Icc L T,
            1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧
            |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧
            η ^ 2 * (Φ η) ^ 2 ≤ K := by
  intro J hJ _hJord
  obtain ⟨βlo, hβlo, hβlo1, hβloJ⟩ := moving_data_coupling_lower J hJ
  let Jplus : Set (Ioi (0 : ℝ)) := Icc ⟨βlo, hβlo⟩ ⟨4, by norm_num⟩
  have hJplus : IsCompact Jplus := RadialCompactness.isCompact_positive_parameter_Icc _ _
  have hJplusOrd : OrdConnected Jplus := ordConnected_Icc
  obtain ⟨Lc, _hLc, c, hc, C, hC, hcore⟩ := core_clearing_out Jplus hJplus hJplusOrd
  let m : ℝ := Real.sqrt βlo / 2
  have hm : 0 < m := half_pos (Real.sqrt_pos.mpr hβlo)
  obtain ⟨Nc, hNc, hcoarse⟩ := coarse_radius_localization Jplus hJplus hJplusOrd m hm
  let A : ℝ := Real.exp c * 2 / c ^ 2
  let L₀ : ℝ := max 1 (max Lc (max (4 * C / m) (8 / m)))
  let K : ℝ := max 1 (max (4 / m) (max (3 + 2 * C) (max (C * (2 + 2 * A)) (C ^ 2 * A))))
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀c : Lc ≤ L₀ := le_max_of_le_right (le_max_left _ _)
  have hL₀C : 4 * C / m ≤ L₀ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hL₀m : 8 / m ≤ L₀ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKm : 4 / m ≤ K := le_max_of_le_right (le_max_left _ _)
  have hKfirst : 3 + 2 * C ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKsecond : C * (2 + 2 * A) ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hKscalar : C ^ 2 * A ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  let Q : ℝ := 2 + 4 * C / m
  have hQ2 : 2 ≤ Q := le_add_of_nonneg_right (div_nonneg (by positivity) hm.le)
  have hQ4 : 4 * C / m ≤ Q := le_add_of_nonneg_left (by norm_num)
  refine ⟨L₀, hL₀1, K, hK1, ?_⟩
  intro α L hL
  obtain ⟨Ncore, _hNcore, hclear⟩ := hcore α
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_moving_data_window (α : ℝ) L Q α.property.1 α.property.2)
  obtain ⟨Nr, _hNr, hrad⟩ := RadialCore.exists_uniform_radius_ge βlo hβlo (max 0 S) (le_max_left _ _)
  let N : ℕ := max Nc (max Ncore Nr)
  have hN : 2 ≤ N := hNc.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T : ℝ := R ^ (α : ℝ)
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  change L < T ∧ T < R ∧ ∀ η ∈ Icc L T, 1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧ |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧ η ^ 2 * (Φ η) ^ 2 ≤ K
  let βpos : Ioi (0 : ℝ) := ⟨(β : ℝ), β.property.1⟩
  have hβplus : βpos ∈ Jplus := ⟨hβloJ β hβ, β.property.2.le⟩
  have hchar := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).2 rfl
  have hnc : Nc ≤ n := (le_max_left Nc (max Ncore Nr)).trans hn
  have hncore : Ncore ≤ n := (le_max_left Ncore Nr).trans ((le_max_right Nc (max Ncore Nr)).trans hn)
  have hnr : Nr ≤ n := (le_max_right Ncore Nr).trans ((le_max_right Nc (max Ncore Nr)).trans hn)
  have hRlarge : max 0 S ≤ R := hrad n hnr (β : ℝ) (hβloJ β hβ) β.property.2.le U hU hmin R hchar.1 hchar.2
  obtain ⟨hR2, hLT, hQT⟩ := hS R ((le_max_right 0 S).trans hRlarge)
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hT0 : 0 < T := by change 0 < R ^ (α : ℝ); linarith
  have hhalf : 2 * T ≤ R := (mul_le_mul_of_nonneg_right hQ2 hT0.le).trans hQT
  have hTR : T < R := by linarith
  let b : ℝ := 2 * (n : ℝ) / R ^ 2
  have hbclose : |b - Real.sqrt (β : ℝ)| < m := (hcoarse βpos hβplus n hnc U hU hmin).2
  have hb : m ≤ b ∧ b ≤ 3 := moving_data_b_bounds hβlo hβlo1 (hβloJ β hβ) β.property.2 hbclose
  have hTscale : 4 * C * T ≤ R * m := (div_le_iff₀ hm).mp (calc
    4 * C * T / m = (4 * C / m) * T := by ring
    _ ≤ Q * T := mul_le_mul_of_nonneg_right hQ4 hT0.le
    _ ≤ R := hQT)
  refine ⟨hLT, hTR, ?_⟩
  intro η hη
  have hη1 : 1 ≤ η := hL1.trans hη.1
  have hη0 : 0 ≤ η := by linarith
  have hr : 1 ≤ R - η := by linarith [hη.2]
  have hηR : η ≤ R := by linarith [hη.2]
  obtain ⟨hΦclear, _hq0, _hq, _hqp, hΓ, hΓp, hΓpp⟩ := hclear βpos hβplus n hncore U hU hmin η ⟨hL₀c.trans (hL.trans hη.1), hη.2⟩
  have hGauss := quadratic_gaussian_bounds hc hη1
  have hΦ0 : 0 ≤ Φ η := (hU.2.2.2.1 (R - η) (by linarith)).1
  have hΦ : Φ η ≤ C * Real.exp (-c * η ^ 2) := by
    have hnonneg : 0 ≤ |deriv Φ η| / (1 + η) := div_nonneg (abs_nonneg _) (by linarith)
    linarith
  have hscale : 4 * C * η ≤ m * R := by nlinarith [mul_le_mul_of_nonneg_left hη.2 (show 0 ≤ 4 * C by positivity)]
  have hsmall : 4 * C ≤ m * η := by
    simpa only [mul_comm] using (div_le_iff₀ hm).mp (hL₀C.trans (hL.trans hη.1))
  have hlarge : 8 ≤ m * η := by
    simpa only [mul_comm] using (div_le_iff₀ hm).mp (hL₀m.trans (hL.trans hη.1))
  have hΓlower := moving_data_gamma_lower hm hC.le hchar.1 hη1 hGauss.1 hb.1 hscale hsmall hlarge hΓ
  have hscaled := moving_data_scaled_jet_bounds hC.le hchar.1 hη1 hηR (Real.exp_pos (-c * η ^ 2)).le hGauss.1 (hm.le.trans hb.1) hb.2 hGauss.2.1 hGauss.2.2 hΦ0 hΦ hΓp hΓpp
  refine ⟨hr, hΓlower.1, ?_, hscaled.1.trans hKfirst, hscaled.2.1.trans hKsecond, hscaled.2.2.trans hKscalar⟩
  exact hΓlower.2.trans (mul_le_mul_of_nonneg_right hKm (by linarith only [hΓlower.1]))

end GiantVortex.RadialFiniteWeber
end
