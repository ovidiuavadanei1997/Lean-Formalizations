module

public import GiantVortex.ExteriorBesselPhysicalCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Actual finite physical coefficient limits from reduced-rate forcing.
The common cutoff precedes the coupling, degree, and full minimizer. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialExterior

/-- The actual two coefficient derivatives are absolutely integrable on one
common parameter cutoff, with their genuine continuous derivative representatives. -/
theorem exists_uniform_physical_coefficient_integrability
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
          let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
          let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * (R + t))
          let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * (R + t))
          let Cg : ℝ → ℝ := fun t => (R + t) * (G t * deriv g1 t - deriv G t * g1 t)
          let Ch : ℝ → ℝ := fun t => (R + t) * (H t * deriv g0 t - deriv H t * g0 t)
          IntegrableOn (deriv Cg) (Ici K) ∧ ContinuousOn (deriv Cg) (Ici K) ∧
            IntegrableOn (deriv Ch) (Ici K) ∧ ContinuousOn (deriv Ch) (Ici K) ∧
            ∀ t ∈ Ici K, HasDerivAt Cg (deriv Cg t) t ∧ HasDerivAt Ch (deriv Ch t) t := by
  obtain ⟨K, hK, M, _, C, hC, N₁, hN₁, hsource⟩ :=
    exists_uniform_physical_source_bounds J hJ hJo ρ hρ hgap
  obtain ⟨N₂, hN₂, hRadius⟩ := exists_uniform_magneticRadius_ge (max 1 ρ⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨K, hK, max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R G H g1 g0 Cg Ch
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN₁.trans hn₁)
  have hRb : max 1 ρ⁻¹ ≤ R := hRadius β n hn₂ U hU hmin
  have hR : 1 ≤ R := (le_max_left _ _).trans hRb
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hRt (t : ℝ) (ht : t ∈ Ici K) : 0 < R + t :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (hK0.trans ht)
  have hρR : 1 ≤ ρ * R := (inv_le_iff_one_le_mul₀' hρ).mp
    ((le_max_right _ _).trans hRb)
  have hdomain (q : ℝ) (hq : ρ ≤ q) : 1 ≤ q * R :=
    hρR.trans (mul_le_mul_of_nonneg_right hq (zero_le_one.trans hR))
  have hrates := exterior_bessel_rate_margins J hρ hgap β hβ
  let Fg : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let Fh : ℝ → ℝ := fun t =>
    -(G t ^ 2 - G t ^ 2 * H t + 3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
  have hFb (t : ℝ) (ht : t ∈ Ici K) :
      Real.exp ((Real.sqrt 2 + 2 * ρ) * t) * |Fg t| ≤ C ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) * |Fh t| ≤ C := by
    have hb := (hsource β hβ n hn₁ U hU hmin).2 t ht
    change Real.exp ((Real.sqrt 2 + 2 * ρ) * t) *
        |(n : ℝ) / (R + t) * (-4 * U.2 (R + t) * H t + 2 * U.2 (R + t) * H t ^ 2)| ≤ C ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) *
        |-((n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2) +
          (n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2 * H t -
          3 * (β : ℝ) * H t ^ 2 + (β : ℝ) * H t ^ 3| ≤ C at hb
    have he := signed_source_normalizations (n : ℝ) (R + t) (U.2 (R + t)) (H t) β
    rw [he.1, he.2] at hb
    exact hb
  have hcG : ContinuousOn G (Ici K) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).1.continuousAt.continuousWithinAt
  have hcH : ContinuousOn H (Ici K) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).2.1.continuousAt.continuousWithinAt
  have hcFg : ContinuousOn Fg (Ici K) :=
    ((hcG.const_mul (-4)).mul hcH).add ((hcG.const_mul 2).mul (hcH.pow 2))
  have hcFh : ContinuousOn Fh (Ici K) :=
    ((((hcG.pow 2).sub ((hcG.pow 2).mul hcH)).add
      ((hcH.pow 2).const_mul (3 * (β : ℝ)))).sub ((hcH.pow 3).const_mul (β : ℝ))).neg
  have unweight (q t v : ℝ) (hb : Real.exp ((q + 2 * ρ) * t) * |v| ≤ C) :
      |v| ≤ C * Real.exp (-(q + 2 * ρ) * t) := by
    calc
      |v| ≤ C / Real.exp ((q + 2 * ρ) * t) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hb)
      _ = C * Real.exp (-(q + 2 * ρ) * t) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have hiG := (ModifiedBessel.normalized_mode_tails_integrable exteriorMagneticRate (1 : Fin 2)
    hR hK0 (hdomain _ hrates.1) (show 0 < 2 * ρ by positivity) hC.le hcFg
    (fun t ht => unweight _ _ _ (hFb t ht).1)).2
  have hiH := (ModifiedBessel.normalized_mode_tails_integrable (exteriorScalarRate β) (0 : Fin 2)
    hR hK0 (hdomain _ hrates.2.2.1) (show 0 < 2 * ρ by positivity) hC.le hcFh
    (fun t ht => unweight _ _ _ (hFb t ht).2)).2
  have hcg : ContinuousOn g1 (Ici K) :=
    (ModifiedBessel.normalized_modes_continuousOn exteriorMagneticRate (1 : Fin 2)
      (zero_lt_one.trans_le hR) hK0).2
  have hch : ContinuousOn g0 (Ici K) :=
    (ModifiedBessel.normalized_modes_continuousOn (exteriorScalarRate β) (0 : Fin 2)
      (zero_lt_one.trans_le hR) hK0).2
  have hdg (t : ℝ) (ht : t ∈ Ici K) : HasDerivAt Cg (-(R + t) * Fg t * g1 t) t :=
    (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).1
  have hdh (t : ℝ) (ht : t ∈ Ici K) : HasDerivAt Ch (-(R + t) * Fh t * g0 t) t :=
    (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).2
  refine ⟨?_, ?_, ?_, ?_, fun t ht =>
    ⟨(hdg t ht).differentiableAt.hasDerivAt, (hdh t ht).differentiableAt.hasDerivAt⟩⟩
  · apply hiG.neg.congr_fun _ measurableSet_Ici
    intro t ht
    rw [(hdg t ht).deriv]
    change -((R + t) * g1 t * Fg t) = -(R + t) * Fg t * g1 t
    ring
  · exact ((((continuous_const.add continuous_id).continuousOn.neg).mul hcFg).mul hcg).congr
      (fun t ht => (hdg t ht).deriv)
  · apply hiH.neg.congr_fun _ measurableSet_Ici
    intro t ht
    rw [(hdh t ht).deriv]
    change -((R + t) * g0 t * Fh t) = -(R + t) * Fh t * g0 t
    ring
  · exact ((((continuous_const.add continuous_id).continuousOn.neg).mul hcFh).mul hch).congr
      (fun t ht => (hdh t ht).deriv)

/-- Actual positive finite physical coefficients exist at a common cutoff.
The normalized magnetic limit is n*A, retaining the exact raw source normalization. -/
theorem exists_uniform_positive_physical_coefficient_limits
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
          let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
          let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * (R + t))
          let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * (R + t))
          let Cg : ℝ → ℝ := fun t => (R + t) * (G t * deriv g1 t - deriv G t * g1 t)
          let Ch : ℝ → ℝ := fun t => (R + t) * (H t * deriv g0 t - deriv H t * g0 t)
          ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
            Tendsto Cg atTop (𝓝 ((n : ℝ) * A)) ∧ Tendsto Ch atTop (𝓝 B) ∧
            StrictMonoOn Cg (Ici K) ∧ StrictMonoOn Ch (Ici K) ∧
            ∀ Y : ℝ, K ≤ Y →
              (Cg Y + ∫ t in Ici Y, deriv Cg t) = (n : ℝ) * A ∧
              (Ch Y + ∫ t in Ici Y, deriv Ch t) = B := by
  obtain ⟨K, hK, N, hN, hdata⟩ :=
    exists_uniform_physical_coefficient_integrability J hJ hJo ρ hρ hgap
  refine ⟨K, hK, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R G H g1 g0 Cg Ch
  obtain ⟨hiG, hcG, hiH, hcH, hD⟩ := hdata β hβ n hn U hU hmin
  have hn2 : 2 ≤ n := hN.trans hn
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans hn2
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast ((by decide : 0 < 2).trans_le hn2)
  have hR : 0 < R := ((radialMagneticRadius_characterization hn2 β.property.1 hU hmin _).mpr rfl).1
  have hRt (t : ℝ) (ht : t ∈ Ici K) : 0 < R + t :=
    add_pos_of_pos_of_nonneg hR ((zero_le_one.trans hK).trans ht)
  have hsign (t : ℝ) (ht : t ∈ Ici K) := physical_coefficient_signs β hn2 hU hmin (hRt t ht)
  have hdg (t : ℝ) (ht : t ∈ Ici K) : 0 < deriv Cg t := by
    have heq : deriv Cg t = -(R + t) *
        (-4 * G t * H t + 2 * G t * H t ^ 2) * g1 t :=
      (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).1.deriv
    rw [heq]
    exact mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hRt t ht)) (hsign t ht).2.2.1)
      (ModifiedBessel.I_one_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hRt t ht)))
  have hdh (t : ℝ) (ht : t ∈ Ici K) : 0 < deriv Ch t := by
    have heq : deriv Ch t = -(R + t) *
        (-(G t ^ 2 - G t ^ 2 * H t + 3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)) * g0 t :=
      (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).2.deriv
    rw [heq]
    exact mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hRt t ht)) (hsign t ht).2.2.2)
      (ModifiedBessel.I_zero_pos _)
  let Lg := Cg K + ∫ t in Ici K, deriv Cg t
  let Lh := Ch K + ∫ t in Ici K, deriv Ch t
  have hLg : 0 < Lg := add_pos_of_pos_of_nonneg (hsign K le_rfl).1
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono
      (fun t ht => (hdg t ht).le)))
  have hLh : 0 < Lh := add_pos_of_pos_of_nonneg (hsign K le_rfl).2.1
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono
      (fun t ht => (hdh t ht).le)))
  have hTG : Tendsto Cg atTop (𝓝 Lg) := coefficient_tendsto_of_integrable_derivative
    (fun t ht => (hD t ht).1) hcG hiG
  have hTH : Tendsto Ch atTop (𝓝 Lh) := coefficient_tendsto_of_integrable_derivative
    (fun t ht => (hD t ht).2) hcH hiH
  have hformulaG (Y : ℝ) (hY : K ≤ Y) :
      (Cg Y + ∫ t in Ici Y, deriv Cg t) = Lg :=
    tendsto_nhds_unique (coefficient_tendsto_of_integrable_derivative
      (fun t ht => (hD t (hY.trans ht)).1)
      (hcG.mono (Ici_subset_Ici.mpr hY)) (hiG.mono_set (Ici_subset_Ici.mpr hY))) hTG
  have hformulaH (Y : ℝ) (hY : K ≤ Y) :
      (Ch Y + ∫ t in Ici Y, deriv Ch t) = Lh :=
    tendsto_nhds_unique (coefficient_tendsto_of_integrable_derivative
      (fun t ht => (hD t (hY.trans ht)).2)
      (hcH.mono (Ici_subset_Ici.mpr hY)) (hiH.mono_set (Ici_subset_Ici.mpr hY))) hTH
  have hscale : (n : ℝ) * (Lg / (n : ℝ)) = Lg := by field_simp [hnpos.ne']
  refine ⟨Lg / (n : ℝ), div_pos hLg hnpos, Lh, hLh, ?_, hTH, ?_, ?_,
    fun Y hY => ⟨(hformulaG Y hY).trans hscale.symm, hformulaH Y hY⟩⟩
  · rw [hscale]
    exact hTG
  · exact strictMonoOn_of_deriv_pos (convex_Ici K)
      (fun t ht => (hD t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => hdg t (interior_subset ht))
  · exact strictMonoOn_of_deriv_pos (convex_Ici K)
      (fun t ht => (hD t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => hdh t (interior_subset ht))

end GiantVortex.RadialExterior
end
