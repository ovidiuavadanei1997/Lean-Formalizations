module

public import GiantVortex.Frozen.NonlinearLeftTraceChartV1
public import GiantVortex.PhysicalChartComparisonUniform
public import GiantVortex.FiniteChartEquationAdapters
public import GiantVortex.PhysicalMagneticComparisonJet
public import GiantVortex.PhysicalPhaseIntervalMembership
public import GiantVortex.LogarithmicGaussianPrefactorAbsorption
public import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 10.8: the physical radial vortex is exponentially close to the unique
finite left chart at its scalar value at K. The literal ODE, boundary conditions
and Gaussian ball characterize that chart; neither physical tail smallness nor
physical ball membership is assumed. Both errors share the displayed constants. -/
theorem physical_no_growing_chart_proof :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall ε c : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cBall ∧ 0 < ε ∧ 0 < c ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let r := ε * (1 + K) ^ (-p)
              let Cph : Ioo (0 : ℝ) 4 → ℝ := fun β => (interfaceOrbit β).1 (-K)
              let I : Ioo (0 : ℝ) 4 → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              ∃ Cpow : ℝ, 0 < Cpow ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Cerr : ℝ, 0 < Cerr ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
                    ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                        let T := Clog * Real.sqrt (Real.log R)
                        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                        let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                        let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                        let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2)
                        ∃ hKT : K < T, ∃ hTR : T < R,
                          2 * T < R - 1 ∧ Φ K ∈ I β ∧
                          Cerr * Real.exp (-c * T ^ 2) ≤ Cpow / R ^ 2 ∧
                          ∃ D E : C(Ico K R, ℝ),
                            D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 ∧
                            (∃ a : ℝ, 0 < a ∧ Tendsto
                              (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                            ∃ d dp : ℝ → ℝ,
                              (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                              (∀ x : Ico K R,
                                HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                              let State := IntervalC1.Jet K T × IntervalC1.Jet K T
                              let k : Icc K T := ⟨K, le_rfl, hKT.le⟩
                              let t : Icc K T := ⟨T, hKT.le, le_rfl⟩
                              let φ : State → Icc K T → ℝ := fun z x => IntervalC1.value z.1 x
                              let φp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.1 x
                              let H : State → Icc K T → ℝ := fun z x => IntervalC1.value z.2 x
                              let Hp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.2 x
                              let γ : State → Icc K T → ℝ := fun z x => Γ₀ x + H z x
                              let γp : State → Icc K T → ℝ := fun z x => Γ₀p x + Hp z x
                              let Sol : ℝ → State → Prop := fun C z =>
                                IntervalGaussian.jetNorm ha cBall p z.1 +
                                  IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φ z k = C ∧
                                (∃ v q : ℝ → ℝ,
                                  (∀ x : Icc K T, v x = φp z x ∧ q x = γp z x) ∧
                                  (∀ x : Icc K T,
                                    HasDerivWithinAt v
                                      (φp z x / (R - x) + ((γ z x) ^ 2 - (β : ℝ)) * φ z x +
                                        (β : ℝ) * (φ z x) ^ 3) (Icc K T) (x : ℝ) ∧
                                    HasDerivWithinAt q
                                      (γp z x / (R - x) + γ z x / (R - x) ^ 2 +
                                        2 * γ z x * (φ z x) ^ 2) (Icc K T) (x : ℝ))) ∧
                                (Real.sqrt (R - T) * φ z t) * dp T -
                                  (Real.sqrt (R - T) * φp z t -
                                    φ z t / (2 * Real.sqrt (R - T))) * d T = 0 ∧
                                H z t = 0 ∧ Hp z t = 0
                              ∃ Z : ℝ → State,
                                ContDiffOn ℝ 1 Z (I β) ∧
                                (∀ C ∈ I β, Sol C (Z C) ∧ ∀ z : State, Sol C z → z = Z C) ∧
                                ∀ x : Icc K T,
                                  |Φ x - φ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Φ x - φp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) ∧
                                  |Γ x - γ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Γ x - γp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) :=
by
  intro J hJ hJo p hp
  obtain ⟨Kc, hKc, Lc, hLc, c₀, cBall, cOut, ε, hc₀, hc₀1,
    hcOut, hcOutBall, hε, hchart⟩ := nonlinear_left_trace_chart J hJ hJo p hp
  obtain ⟨Km, hKm, Lm, c, hLm, hc, hcompare⟩ :=
    RadialCore.exists_uniform_physical_chart_comparison J hJ p cBall ε hp
      (hcOut.trans hcOutBall) hε
  refine ⟨max Kc Km, hKc.trans (le_max_left _ _),
    max Lc (max Lm (1 + 1 / (c / 4))), hLc.trans_le (le_max_left _ _),
    c₀, cBall, ε, c, hc₀, hc₀1, hcOut.trans hcOutBall, hε, hc, ?_⟩
  intro K hK ha r Cph I
  obtain ⟨_Zinf, _dZinf, _hlim, _hcZ, _hcdZ, _hphase, hfinite⟩ :=
    hchart K ((le_max_left _ _).trans hK)
  obtain ⟨Cerr, hCerr, hcompare⟩ := hcompare K ((le_max_right _ _).trans hK)
  refine ⟨1, by norm_num, fun Clog hClog => ?_⟩
  obtain ⟨_Ccmp, _Cparam, _hCcmp, _hCparam, Nc, hNc, _hparam, hfinite⟩ :=
    hfinite Clog ((le_max_left _ _).trans hClog)
  obtain ⟨Nm, hNm, hcompare⟩ := hcompare Clog
    (((le_max_left _ _).trans (le_max_right _ _)).trans hClog)
  obtain ⟨Np, hNp, hphase⟩ :=
    NonlinearLeft.exists_uniform_physical_phase_membership J hJ K c₀ hc₀
  obtain ⟨Nq, hNq, hpower⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_prefactor_logarithmic_tail_le_inv_sq hc
      (((le_max_right _ _).trans (le_max_right _ _)).trans hClog) Cerr)
  refine ⟨Cerr, hCerr, max Nc (max Nm (max Np Nq)), hNc.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R T Φ Γ Γ₀ Γ₀p V₀
  have hnparts : Nc ≤ n ∧ Nm ≤ n ∧ Np ≤ n ∧ Nq ≤ n :=
    ⟨(le_max_left _ _).trans hn,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn,
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn⟩
  obtain ⟨hKT, hTR, hgeom, D, E, hDK, _hDpos, hlim, d, dp, hrep, hODE,
    Z, hZC1, hZsol, _htrace⟩ := hfinite ⟨β, hβ⟩ n hnparts.1 U hU hmin
  have hphysical : Φ K ∈ I β := hphase β hβ n hnparts.2.2.1 U hU hmin
  refine ⟨hKT, hTR, hgeom, hphysical, hpower β hβ n hnparts.2.2.2 U hU hmin,
    D, E, hDK, hlim, d, dp, hrep, hODE, Z, hZC1,
    fun C hC => ⟨(hZsol C hC).1, (hZsol C hC).2.1⟩, ?_⟩
  obtain ⟨_hKTm, _hTRm, _ham, _hgeomm, hcompare⟩ :=
    hcompare β hβ n hnparts.2.1 U hU hmin
  obtain ⟨hball, hleft, ⟨v, q, hchartRep, hchartEq⟩, hW, hH, hHp⟩ :=
    (hZsol (Φ K) hphysical).1
  have heq := NonlinearLeft.chart_equations_of_representatives hKT.le hTR
    (Z (Φ K)).1 (Z (Φ K)).2 v q hchartRep hchartEq
  have hpoint := hcompare D E hDK
    ⟨d, dp, hrep, fun x => ⟨by simpa only [(hrep x).2] using (hODE x).1, (hODE x).2⟩⟩
    hlim (Z (Φ K)).1 (Z (Φ K)).2 hball hleft
    (fun x => (heq x).1) (fun x => (heq x).2)
    (by
      change (Real.sqrt (R - T) * IntervalC1.value (Z (Φ K)).1 ⟨T, hKT.le, le_rfl⟩) *
        E ⟨T, hKT.le, hTR⟩ -
        (Real.sqrt (R - T) * IntervalC1.velocity (Z (Φ K)).1 ⟨T, hKT.le, le_rfl⟩ -
          IntervalC1.value (Z (Φ K)).1 ⟨T, hKT.le, le_rfl⟩ / (2 * Real.sqrt (R - T))) *
        D ⟨T, hKT.le, hTR⟩ = 0
      rw [← (hrep ⟨T, hKT.le, hTR⟩).1, ← (hrep ⟨T, hKT.le, hTR⟩).2]
      exact hW)
    hH hHp
  intro x
  have hmag := RadialCore.physical_magnetic_first_jet_difference
    ((by decide : 1 ≤ 2).trans (hNc.trans hnparts.1)) hU hmin (x.property.2.trans_lt hTR)
    (IntervalC1.value (Z (Φ K)).2 x) (IntervalC1.velocity (Z (Φ K)).2 x)
  refine ⟨(hpoint x).1, ?_⟩
  change |Γ x - (Γ₀ x + IntervalC1.value (Z (Φ K)).2 x)| + (1 + (x : ℝ))⁻¹ *
    |deriv Γ x - (Γ₀p x + IntervalC1.velocity (Z (Φ K)).2 x)| ≤ Cerr * Real.exp (-c * T ^ 2)
  rw [hmag.1, hmag.2]
  exact (hpoint x).2

end GiantVortex
end
