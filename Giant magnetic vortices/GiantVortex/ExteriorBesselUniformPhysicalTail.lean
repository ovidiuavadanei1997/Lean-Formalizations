module

public import GiantVortex.ExteriorBesselPhysicalAmplitudeBounds
public import GiantVortex.ExteriorBesselPhysicalRealization
public import GiantVortex.ExteriorBesselTerminalRelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical radial tail, obtained from reduced-rate bounds before
establishing sharp weighted membership. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialExterior

/-- Source integral convergence in the translated variable u = R + t for
every positive cutoff. Extend the large-radius estimate over the compact
prefix, retaining the raw magnetic factor i₁(u)/u and the scalar factor u. -/
theorem exists_uniform_physical_source_integrability
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
          let Fa : ℝ → ℝ := fun t => -4 * U.2 (R + t) * H t + 2 * U.2 (R + t) * H t ^ 2
          let Fη : ℝ → ℝ := fun t =>
            -((n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2) +
              (n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2 * H t -
              3 * (β : ℝ) * H t ^ 2 + (β : ℝ) * H t ^ 3
          ∀ Y : ℝ, 0 < Y →
            IntegrableOn (fun t => Fa t * ((R + t) * g1 t) / (R + t)) (Ici Y) ∧
            IntegrableOn (fun t => (R + t) * Fη t * g0 t) (Ici Y) ∧
            IntegrableOn (deriv Cg) (Ici Y) ∧ IntegrableOn (deriv Ch) (Ici Y) := by
  obtain ⟨K, _, N, hN, hdata⟩ :=
    exists_uniform_physical_coefficient_integrability J hJ hJo ρ hρ hgap
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R G H g1 g0 Cg Ch Fa Fη Y hY
  obtain ⟨hiG, _, hiH, _, _⟩ := hdata β hβ n hn U hU hmin
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN.trans hn)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
  have hR : 0 < R :=
    ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1
  have hRt (t : ℝ) (ht : t ∈ Ici Y) : 0 < R + t := add_pos hR (hY.trans_le ht)
  let Fg : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let Fh : ℝ → ℝ := fun t =>
    -(G t ^ 2 - G t ^ 2 * H t + 3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
  have hcG : ContinuousOn G (Ici Y) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).1.continuousAt.continuousWithinAt
  have hcH : ContinuousOn H (Ici Y) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).2.1.continuousAt.continuousWithinAt
  have hcFg : ContinuousOn Fg (Ici Y) :=
    ((hcG.const_mul (-4)).mul hcH).add ((hcG.const_mul 2).mul (hcH.pow 2))
  have hcFh : ContinuousOn Fh (Ici Y) :=
    ((((hcG.pow 2).sub ((hcG.pow 2).mul hcH)).add
      ((hcH.pow 2).const_mul (3 * (β : ℝ)))).sub ((hcH.pow 3).const_mul (β : ℝ))).neg
  have hcg : ContinuousOn g1 (Ici Y) :=
    (ModifiedBessel.normalized_modes_continuousOn exteriorMagneticRate (1 : Fin 2)
      hR hY.le).2
  have hch : ContinuousOn g0 (Ici Y) :=
    (ModifiedBessel.normalized_modes_continuousOn (exteriorScalarRate β) (0 : Fin 2)
      hR hY.le).2
  have hdg (t : ℝ) (ht : t ∈ Ici Y) : HasDerivAt Cg (-(R + t) * Fg t * g1 t) t :=
    (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).1
  have hdh (t : ℝ) (ht : t ∈ Ici Y) : HasDerivAt Ch (-(R + t) * Fh t * g0 t) t :=
    (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).2
  have extend {d : ℝ → ℝ} (hi : IntegrableOn d (Ici K)) (hc : ContinuousOn d (Ici Y)) :
      IntegrableOn d (Ici Y) := by
    have hc' : ContinuousOn d (Icc Y K) := hc.mono Icc_subset_Ici_self
    apply (hc'.integrableOn_Icc.union hi).mono_set
    intro t ht
    exact (le_total t K).imp (fun h => ⟨ht, h⟩) (fun h => h)
  have hg : IntegrableOn (deriv Cg) (Ici Y) := extend hiG
    ((((continuous_const.add continuous_id).continuousOn.neg).mul hcFg).mul hcg |>.congr
      (fun t ht => (hdg t ht).deriv))
  have hh : IntegrableOn (deriv Ch) (Ici Y) := extend hiH
    ((((continuous_const.add continuous_id).continuousOn.neg).mul hcFh).mul hch |>.congr
      (fun t ht => (hdh t ht).deriv))
  refine ⟨?_, ?_, hg, hh⟩
  · have hi : IntegrableOn (fun t => -deriv Cg t / (n : ℝ)) (Ici Y) :=
      (show Integrable (deriv Cg) (volume.restrict (Ici Y)) from hg).neg.div_const _
    apply hi.congr_fun _ measurableSet_Ici
    intro t ht
    have he : (n : ℝ) / (R + t) * Fa t = Fg t :=
      (signed_source_normalizations n (R + t) (U.2 (R + t)) (H t) β).1
    change -deriv Cg t / (n : ℝ) = Fa t * ((R + t) * g1 t) / (R + t)
    rw [(hdg t ht).deriv, ← he]
    field_simp [hn0, (hRt t ht).ne']
  · apply hh.neg.congr_fun _ measurableSet_Ici
    intro t ht
    have he : Fη t = Fh t :=
      (signed_source_normalizations n (R + t) (U.2 (R + t)) (H t) β).2
    change -deriv Ch t = (R + t) * Fη t * g0 t
    rw [(hdh t ht).deriv, he, neg_mul, neg_mul, neg_neg]

/-- Uniform realization of the physical terminal equations in the sharp
space. Both the amplitude bound and the bound on the norm precede the choice
of any prescribed amplitude set. -/
theorem exists_uniform_physical_volterra_tail
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ Cphys : ℝ, 0 < Cphys ∧ ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let hnpos : 0 < n := (by decide : 0 < 2).trans_le (hN.trans hn)
          let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
            ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
          let G : ℝ → ℝ := fun t => (n : ℝ) / ((R : ℝ) + t) * U.2 ((R : ℝ) + t)
          let H : ℝ → ℝ := fun t => 1 - U.1 ((R : ℝ) + t)
          1 ≤ (R : ℝ) ∧ 1 ≤ Real.sqrt 2 * (R : ℝ) ∧
          1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) ∧
          ∃ Ahat Bhat : ℝ, 0 < exteriorMagneticCoefficient n hnpos R Ahat ∧
            0 < exteriorScalarCoefficient β R Bhat ∧ |Ahat| + |Bhat| ≤ Cphys ∧
            ∀ Y : Ioi (0 : ℝ), K ≤ (Y : ℝ) →
              ∃ z : ExteriorC2Space β Y, ‖z‖ ≤ D ∧
                ExteriorVolterraRelation n hnpos R
                  (exteriorMagneticCoefficient n hnpos R Ahat)
                  (exteriorScalarCoefficient β R Bhat) z z ∧
                ∀ y : Ici (Y : ℝ), PairedHalfLineC2.fieldG z 0 y = G y ∧
                  PairedHalfLineC2.fieldH z 0 y = H y := by
  obtain ⟨K, hK, M, _, C, hC, N₁, hN₁, hsource⟩ :=
    exists_uniform_physical_source_bounds J hJ hJo ρ hρ hgap
  obtain ⟨_, _, Cphys, hCphys, N₂, _, hamp⟩ :=
    exists_uniform_physical_amplitudes J hJ hJo ρ hρ hgap
  obtain ⟨N₃, _, hRadius⟩ := exists_uniform_magneticRadius_ge (max 1 ρ⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨L, hL, hrealize⟩ := exists_uniform_exterior_realization_from_terminal ρ hρ
  refine ⟨K, hK, Cphys, hCphys, L * (Cphys + C + C), by positivity,
    max N₁ (max N₂ N₃), hN₁.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin hnpos R G H
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN₁.trans hn₁)
  have hRb : max 1 ρ⁻¹ ≤ (R : ℝ) := hRadius β n hn₃ U hU hmin
  have hR : 1 ≤ (R : ℝ) := (le_max_left _ _).trans hRb
  have hρR : 1 ≤ ρ * (R : ℝ) := (inv_le_iff_one_le_mul₀' hρ).mp
    ((le_max_right _ _).trans hRb)
  have hrates := exterior_bessel_rate_margins J hρ hgap β hβ
  have hmR := hρR.trans (mul_le_mul_of_nonneg_right hrates.1 R.property.le)
  have hμR := hρR.trans (mul_le_mul_of_nonneg_right hrates.2.2.1 R.property.le)
  obtain ⟨a, _, b, _, hA, hB, hTG, hTH, _, hab⟩ := hamp β hβ n hn₂ U hU hmin
  refine ⟨hR, hmR, hμR, a, b, hA, hB, hab, ?_⟩
  intro Y hKY
  have hRt (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) : 0 < (R : ℝ) + t :=
    add_pos R.property (Y.property.trans_le ht)
  let Fg : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let Fh : ℝ → ℝ := fun t =>
    -(G t ^ 2 - G t ^ 2 * H t + 3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
  have hFb (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) :
      Real.exp ((Real.sqrt 2 + 2 * ρ) * t) * |Fg t| ≤ C ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) * |Fh t| ≤ C := by
    have hb := (hsource β hβ n hn₁ U hU hmin).2 t (hKY.trans ht)
    change Real.exp ((Real.sqrt 2 + 2 * ρ) * t) *
        |(n : ℝ) / ((R : ℝ) + t) * (-4 * U.2 ((R : ℝ) + t) * H t + 2 * U.2 ((R : ℝ) + t) * H t ^ 2)| ≤ C ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) *
        |-((n : ℝ) ^ 2 / ((R : ℝ) + t) ^ 2 * U.2 ((R : ℝ) + t) ^ 2) +
          (n : ℝ) ^ 2 / ((R : ℝ) + t) ^ 2 * U.2 ((R : ℝ) + t) ^ 2 * H t -
          3 * (β : ℝ) * H t ^ 2 + (β : ℝ) * H t ^ 3| ≤ C at hb
    have he := signed_source_normalizations (n : ℝ) ((R : ℝ) + t) (U.2 ((R : ℝ) + t)) (H t) β
    rw [he.1, he.2] at hb
    exact hb
  have hcG : ContinuousOn G (Ici (Y : ℝ)) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).1.continuousAt.continuousWithinAt
  have hcH : ContinuousOn H (Ici (Y : ℝ)) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).2.1.continuousAt.continuousWithinAt
  have hcFg : ContinuousOn Fg (Ici (Y : ℝ)) :=
    ((hcG.const_mul (-4)).mul hcH).add ((hcG.const_mul 2).mul (hcH.pow 2))
  have hcFh : ContinuousOn Fh (Ici (Y : ℝ)) :=
    ((((hcG.pow 2).sub ((hcG.pow 2).mul hcH)).add
      ((hcH.pow 2).const_mul (3 * (β : ℝ)))).sub ((hcH.pow 3).const_mul (β : ℝ))).neg
  have unweight (q t v : ℝ) (hb : Real.exp ((q + 2 * ρ) * t) * |v| ≤ C) :
      |v| ≤ C * Real.exp (-(q + 2 * ρ) * t) := by
    calc
      |v| ≤ C / Real.exp ((q + 2 * ρ) * t) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hb)
      _ = C * Real.exp (-(q + 2 * ρ) * t) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have weaken (q t v : ℝ) (ht : t ∈ Ici (Y : ℝ))
      (hb : Real.exp ((q + 2 * ρ) * t) * |v| ≤ C) :
      |v| ≤ C * Real.exp (-(q + ρ) * t) :=
    (unweight _ _ _ hb).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hρ])
        (Y.property.le.trans ht))) hC.le)
  have hb (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) :
      |Fg t| ≤ C * Real.exp (-(Real.sqrt 2 + ρ) * t) ∧
      |Fh t| ≤ C * Real.exp (-(Real.sqrt (2 * (β : ℝ)) + ρ) * t) :=
    ⟨weaken _ _ _ ht (hFb t ht).1, weaken _ _ _ ht (hFb t ht).2⟩
  have hjets (t : ℝ) (ht : t ∈ Ici (Y : ℝ)) :
      (|G t| ≤ M ∧ |deriv G t| ≤ M) ∧ (|H t| ≤ M ∧ |deriv H t| ≤ M) := by
    have strip (q v : ℝ) (hq : ρ ≤ q)
        (hv : |Real.exp ((q - ρ) * t) * v| ≤ M) : |v| ≤ M := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hv
      exact (le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hq) (Y.property.le.trans ht)))).trans hv
    have hj := (hsource β hβ n hn₁ U hU hmin).1 t (hKY.trans ht)
    have h0 := hj 0 (by decide)
    have h1 := hj 1 (by decide)
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
    exact ⟨⟨strip _ _ hrates.1 h0.1, strip _ _ hrates.1 h1.1⟩,
      strip _ _ hrates.2.2.1 h0.2, strip _ _ hrates.2.2.1 h1.2⟩
  have hode (x : ℝ) (hx : x ∈ Ici (Y : ℝ)) :=
    physical_translated_equations hn1 hU hmin (hRt x hx)
  let A := exteriorMagneticCoefficient n hnpos R a
  let B := exteriorScalarCoefficient β R b
  have hlg : Tendsto (fun x : Ici (Y : ℝ) => ((R : ℝ) + (x : ℝ)) *
      (G x * deriv (fun v : ℝ => ModifiedBessel.I 1 (Real.sqrt 2 * v)) ((R : ℝ) + (x : ℝ)) -
        deriv G x * ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + (x : ℝ)))))
      atTop (𝓝 ((n : ℝ) * A)) := by
    apply (tendsto_comp_val_Ici_atTop (a := (Y : ℝ)) |>.mpr hTG).congr
    intro x
    exact congrArg (fun d => ((R : ℝ) + (x : ℝ)) * (G x * d -
      deriv G x * ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + (x : ℝ)))))
      (deriv_comp_const_add (fun v : ℝ => ModifiedBessel.I 1 (Real.sqrt 2 * v)) (R : ℝ) x)
  have hlh : Tendsto (fun x : Ici (Y : ℝ) => ((R : ℝ) + (x : ℝ)) *
      (H x * deriv (fun v : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * v))
        ((R : ℝ) + (x : ℝ)) -
        deriv H x * ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (x : ℝ)))))
      atTop (𝓝 B) := by
    apply (tendsto_comp_val_Ici_atTop (a := (Y : ℝ)) |>.mpr hTH).congr
    intro x
    exact congrArg (fun d => ((R : ℝ) + (x : ℝ)) * (H x * d -
      deriv H x * ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (x : ℝ)))))
      (deriv_comp_const_add (fun v : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * v))
        (R : ℝ) x)
  have hterminal := exterior_terminal_pair hρ β R Y hR hmR hμR n A B G H (deriv G) (deriv H)
    Fg Fh hC.le hC.le hcFg hcFh hb
    (fun x hx => ((hode x hx).1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
    (fun x hx => ((hode x hx).2.1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
    (fun x hx => ((((hode x hx).1.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.congr_deriv (hode x hx).2.2.1).hasDerivWithinAt)
    (fun x hx => ((((hode x hx).2.1.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.congr_deriv (hode x hx).2.2.2).hasDerivWithinAt)
    hjets hlg hlh
  obtain ⟨z, hzn, hz⟩ := hrealize β R Y hrates.1 hrates.2.2.1 hR hmR hμR n hnpos
    a b C C hC.le hC.le Fg Fh G H hcFg hcFh (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
    (fun t ht => (hterminal t ht).1.2) (fun t ht => (hterminal t ht).2.2)
  exact ⟨z, hzn.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left hab C) C) hL.le),
    exterior_relation_of_terminal_pair β R Y n hnpos A B z G H hz hterminal, hz⟩

end GiantVortex.RadialExterior
end
