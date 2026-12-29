module

public import GiantVortex.RadialUniformExteriorDecay
public import GiantVortex.RadialUniformCoreGaussian
public import GiantVortex.RadialUniformLocalC2
import GiantVortex.InterfaceParameterWindow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! Joint actual-minimizer inputs for the fixed-cutoff virial estimate.
The independent Gaussian, local-jet and exterior constants are combined before
the parameter, degree or minimizer is selected. -/

public section
open Set
namespace GiantVortex.RadialLocalization

theorem exists_uniform_virial_data (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ L : ℝ, 0 < L ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∃ A : ℝ, 0 < A ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧
        ∃ C : ℝ, 0 < C ∧ ∃ rate : ℝ, 0 < rate ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
            ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            1 ≤ R ∧ L < R ∧ K ≤ R ∧
            (∀ u ∈ Ioc (0 : ℝ) (R - L),
              u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2)) ∧
            deriv U.1 (R - L) ≤ D ∧
            (∀ u ∈ Ioc (R - L) (R + K), |(n : ℝ) / u * U.2 u| ≤ D) ∧
            (∀ u ∈ Ioi (R + K), (n : ℝ) / u * U.2 u ≤ C * Real.exp (-rate * (u - (R + K)))) ∧
            (∀ u ∈ Ioi (R + K), 1 - U.1 u ≤ C * Real.exp (-rate * (u - (R + K)))) := by
  obtain ⟨b, _, hb, _, _, hβlo⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨A, hA, c, hc, L, hL, Ng, hNg, hg⟩ := RadialCore.exists_uniform_weighted_core_gaussian b hb
  obtain ⟨K, hK, rate, hrate, C, hC, Ne, hNe, he⟩ := RadialExterior.exists_uniform_exterior_decay J hJ
  let M : ℝ := max L K
  have hLM : L ≤ M := le_max_left _ _
  have hKM : K ≤ M := le_max_right _ _
  obtain ⟨D, hD, Nd, _hNd, hd⟩ := RadialCore.exists_uniform_translated_c2_bounds b hb M
    (hL.le.trans hLM)
  refine ⟨L, hL, K, hK, A, hA, c, hc, D, hD, C, hC, rate, hrate,
    max Ng (max Ne Nd), hNg.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R
  have hng : Ng ≤ n := (le_max_left _ _).trans hn
  have hne : Ne ≤ n := ((le_max_left Ne Nd).trans (le_max_right Ng (max Ne Nd))).trans hn
  have hnd : Nd ≤ n := ((le_max_right Ne Nd).trans (le_max_right Ng (max Ne Nd))).trans hn
  have hchar := (radialMagneticRadius_characterization (hNg.trans hng) β.property.1 hU hmin R).mpr rfl
  have hbβ := hβlo β (subset_closure hβ)
  obtain ⟨hR2, hMR, _hφC, _hΓC, hlocal⟩ := hd n hnd β hbβ β.property.2.le U hU hmin R hchar.1 hchar.2
  have hgauss := hg n hng β hbβ β.property.2.le U hU hmin R hchar.1 hchar.2
  have hexterior := he β hβ n hne U hU hmin
  have hleft : -L ∈ Icc (-M) M := ⟨neg_le_neg hLM, by linarith only [hL, hLM]⟩
  have hjet := (hlocal (-L) hleft).2.2.1
  rw [deriv_comp_const_add] at hjet
  simp only [← sub_eq_add_neg] at hjet
  refine ⟨by linarith only [hR2], by linarith only [hMR, hLM, hL],
    by linarith only [hMR, hKM, hK], ?_, (le_abs_self _).trans hjet, ?_, ?_, ?_⟩
  · intro u hu
    exact hgauss u hu.1 (by linarith only [hu.2])
  · intro u hu
    have hy : u - R ∈ Icc (-M) M :=
      ⟨by linarith only [hu.1, hLM], by linarith only [hu.2, hKM]⟩
    have hh := (hlocal (u - R) hy).2.1
    simpa only [add_sub_cancel] using hh
  · intro u hu
    exact (hexterior.2 u hu.le).2.1
  · intro u hu
    exact (hexterior.2 u hu.le).2.2.2

end GiantVortex.RadialLocalization
end
