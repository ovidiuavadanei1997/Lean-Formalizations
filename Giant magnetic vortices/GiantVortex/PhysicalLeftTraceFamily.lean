module

public import GiantVortex.Frozen.NonlinearLeftTraceChartV1
public import GiantVortex.PhysicalChartComparisonUniform
public import GiantVortex.FiniteChartEquationAdapters
public import GiantVortex.PhysicalMagneticComparisonJet
public import GiantVortex.PhysicalPhaseIntervalMembership
public import GiantVortex.LogarithmicGaussianPrefactorAbsorption
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.HalfLineAffineTraceIdentity
public import GiantVortex.IntervalAffineTraceContinuity
public import GiantVortex.ChartEndpointComparison
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! One limiting chart retains its derivative and raw tangent line while the
same finite chart is compared with every actual radial minimizer. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_physical_left_trace_family :
    let leftData : Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
          (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ c₀ : ℝ, 0 < c₀ ∧
          let a : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
          let I : J → Set ℝ := fun β => {C | |C - a β| ≤ c₀ * a β}
          ∃ Θ dΘ : J → ℝ → (Fin 4 → ℝ),
            (∀ β : J, ∀ C ∈ I β, HasDerivWithinAt (Θ β) (dΘ β C) (I β) C) ∧
            ContinuousOn (fun t : J × ℝ => dΘ t.1 t.2) {t | t.2 ∈ I t.1} ∧
            (∀ β : J,
              Θ β (a β) = ![(interfaceOrbit β.val).1 (-K), (interfaceOrbit β.val).2 (-K),
                deriv (interfaceOrbit β.val).1 (-K), deriv (interfaceOrbit β.val).2 (-K)]) ∧
            (∀ β : J, Set.range (fun t : ℝ => t • dΘ β (a β)) = leftData β.val K) ∧
            ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
                ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
                ∀ hmin : (∀ V, RadialAdmissible n β.val V →
                  radialEnergy n β.val U ≤ radialEnergy n β.val V),
                  let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
                  let Φ : ℝ → ℝ := fun y => U.1 (R + y)
                  let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
                  U.1 (R - K) ∈ I β ∧
                    ‖(![Φ (-K), Γ (-K), deriv Φ (-K), deriv Γ (-K)] : Fin 4 → ℝ) -
                      Θ β (U.1 (R - K))‖ ≤ D / R := by
  intro leftData J hJ hJo
  obtain ⟨Kc, hKc, Lc, hLc, c₀, cBall, cOut, ε, hc₀, _hc₀1,
    hcOut, hcOutBall, hε, hchart⟩ := nonlinear_left_trace_chart J hJ hJo 0 (le_refl 0)
  obtain ⟨Km, _hKm, Lm, c, _hLm, hc, hcompare⟩ :=
    RadialCore.exists_uniform_physical_chart_comparison J hJ 0 cBall ε (le_refl 0)
      (hcOut.trans hcOutBall) hε
  refine ⟨max Kc Km, hKc.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨Z, dZ, hlim, _hΘjoint, hDjoint, hphase, hfinite⟩ :=
    hchart K ((le_max_left _ _).trans hK)
  refine ⟨c₀, hc₀, ?_⟩
  intro a I
  let Θ : J → ℝ → (Fin 4 → ℝ) := fun β C =>
    ![HalfLineC1.value (Z β C).fst ⟨K, le_rfl⟩,
      Real.sqrt (β.val : ℝ) * K + HalfLineC1.value (Z β C).snd ⟨K, le_rfl⟩,
      -HalfLineC1.velocity (Z β C).fst ⟨K, le_rfl⟩,
      -(Real.sqrt (β.val : ℝ) + HalfLineC1.velocity (Z β C).snd ⟨K, le_rfl⟩)]
  let dΘ : J → ℝ → (Fin 4 → ℝ) := fun β C =>
    ![HalfLineC1.value (dZ β C).fst ⟨K, le_rfl⟩,
      HalfLineC1.value (dZ β C).snd ⟨K, le_rfl⟩,
      -HalfLineC1.velocity (dZ β C).fst ⟨K, le_rfl⟩,
      -HalfLineC1.velocity (dZ β C).snd ⟨K, le_rfl⟩]
  have hΘd : ∀ β : J, ∀ C ∈ I β, HasDerivWithinAt (Θ β) (dΘ β C) (I β) C :=
    fun β C hC => ((hlim β).2.2 C hC).2.2.1
  have hUinf (β : J) : InterfaceSolution β.val (interfaceOrbit β.val) :=
    ((interfaceOrbit_characterization β.val).1 _).mpr rfl
  have hphaseFull (β : J) :
      Θ β (a β) = ![(interfaceOrbit β.val).1 (-K), (interfaceOrbit β.val).2 (-K),
        deriv (interfaceOrbit β.val).1 (-K), deriv (interfaceOrbit β.val).2 (-K)] :=
    HalfLineC1.affine_leftTrace_eq (Z β (a β)).fst (Z β (a β)).snd
      (interfaceOrbit β.val).1 (interfaceOrbit β.val).2 (Real.sqrt (β.val : ℝ))
      ((hUinf β).1.differentiable (by norm_num))
      ((hUinf β).2.1.differentiable (by norm_num)) (hphase β).1
  refine ⟨Θ, dΘ, hΘd, hDjoint, hphaseFull, fun β => (hphase β).2, ?_⟩
  obtain ⟨Cerr, _hCerr, hcompare⟩ := hcompare K ((le_max_right _ _).trans hK)
  let Clog := max Lc (max Lm (1 + 1 / (c / 4)))
  obtain ⟨Ccmp, _Cparam, hCcmp, _hCparam, Nc, hNc, _hparam, hfinite⟩ :=
    hfinite Clog (le_max_left _ _)
  obtain ⟨Nm, _hNm, hcompare⟩ := hcompare Clog
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Np, _hNp, hmember⟩ :=
    exists_uniform_physical_phase_membership J hJ K c₀ hc₀
  obtain ⟨Nq, _hNq, hpower⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_prefactor_logarithmic_tail_le_inv_sq (A := Clog) hc
      ((le_max_right _ _).trans (le_max_right _ _)) Cerr)
  have hK1 : 1 ≤ K := hKc.trans ((le_max_left _ _).trans hK)
  refine ⟨(1 + K) * 2 + Ccmp, by linarith only [hK1, hCcmp],
    max Nc (max Nm (max Np Nq)), hNc.trans (le_max_left _ _), ?_⟩
  intro β n hn U hU hmin R Φ Γ
  have hnparts : Nc ≤ n ∧ Nm ≤ n ∧ Np ≤ n ∧ Nq ≤ n :=
    ⟨(le_max_left _ _).trans hn,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn,
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn⟩
  let T := Clog * Real.sqrt (Real.log R)
  obtain ⟨hKT, hTR, _hgeom, D, E, hDK, _hDpos, hreglim, d, dp, hrep, hODE,
    Zn, hZnC1, hZnsol, hTrcmp⟩ := hfinite β n hnparts.1 U hU hmin
  have hphysical : U.1 (R - K) ∈ I β :=
    hmember β.val β.property n hnparts.2.2.1 U hU hmin
  refine ⟨hphysical, ?_⟩
  let kf : Icc K T := ⟨K, le_rfl, hKT.le⟩
  let Θn : ℝ → (Fin 4 → ℝ) := fun C =>
    ![IntervalC1.value (Zn C).1 kf,
      (n : ℝ) / (R - K) - n * (R - K) / R ^ 2 + IntervalC1.value (Zn C).2 kf,
      -IntervalC1.velocity (Zn C).1 kf,
      -((n : ℝ) / (R - K) ^ 2 + n / R ^ 2 + IntervalC1.velocity (Zn C).2 kf)]
  have hΘncont : ContinuousOn Θn (I β) :=
    (IntervalC1.continuous_affine_leftTrace kf
      ((n : ℝ) / (R - K) - n * (R - K) / R ^ 2)
      ((n : ℝ) / (R - K) ^ 2 + n / R ^ 2)).comp_continuousOn hZnC1.continuousOn
  have hΘcont : ContinuousOn (Θ β) (I β) :=
    fun C hC => (hΘd β C hC).continuousWithinAt
  have hIcompact : IsCompact (I β) := by
    simpa only [Metric.closedBall, Real.dist_eq, I] using
      isCompact_closedBall (a β) (c₀ * a β)
  obtain ⟨B, hB⟩ := hIcompact.bddAbove_image (hΘncont.sub hΘcont).norm
  have hbounded : BddAbove (Set.range (fun C : I β => ‖Θn C.val - Θ β C.val‖)) :=
    ⟨B, fun _ ⟨C, hC⟩ => hC ▸ hB ⟨C.val, C.property, rfl⟩⟩
  have hcmp : ‖Θn (U.1 (R - K)) - Θ β (U.1 (R - K))‖ ≤ Ccmp / R :=
    (le_ciSup hbounded ⟨U.1 (R - K), hphysical⟩).trans hTrcmp
  let A := U.1 (R - K)
  obtain ⟨_hKTm, _hTRm, _ham, _hgeomm, hcompare⟩ :=
    hcompare β.val β.property n hnparts.2.1 U hU hmin
  obtain ⟨hball, hleft, ⟨v, q, hchartRep, hchartEq⟩, hW, hH, hHp⟩ :=
    (hZnsol A hphysical).1
  have heq := chart_equations_of_representatives hKT.le hTR
    (Zn A).1 (Zn A).2 v q hchartRep hchartEq
  have hpoint := hcompare D E hDK
    ⟨d, dp, hrep, fun x => ⟨by simpa only [(hrep x).2] using (hODE x).1, (hODE x).2⟩⟩
    hreglim (Zn A).1 (Zn A).2 hball hleft
    (fun x => (heq x).1) (fun x => (heq x).2)
    (by
      change (Real.sqrt (R - T) * IntervalC1.value (Zn A).1 ⟨T, hKT.le, le_rfl⟩) *
        E ⟨T, hKT.le, hTR⟩ -
        (Real.sqrt (R - T) * IntervalC1.velocity (Zn A).1 ⟨T, hKT.le, le_rfl⟩ -
          IntervalC1.value (Zn A).1 ⟨T, hKT.le, le_rfl⟩ / (2 * Real.sqrt (R - T))) *
        D ⟨T, hKT.le, hTR⟩ = 0
      rw [← (hrep ⟨T, hKT.le, hTR⟩).1, ← (hrep ⟨T, hKT.le, hTR⟩).2]
      exact hW) hH hHp
  let Φr : ℝ → ℝ := fun η => U.1 (R - η)
  let Γr : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  have hpow : Cerr * Real.exp (-c * T ^ 2) ≤ 1 / R ^ 2 :=
    hpower β.val β.property n hnparts.2.2.2 U hU hmin
  have hφbound : |Φr K - IntervalC1.value (Zn A).1 kf| + (1 + K)⁻¹ *
      |deriv Φr K - IntervalC1.velocity (Zn A).1 kf| ≤ 1 / R ^ 2 :=
    (hpoint kf).1.trans hpow
  have hmag := RadialCore.physical_magnetic_first_jet_difference
    ((by decide : 1 ≤ 2).trans (hNc.trans hnparts.1)) hU hmin (hKT.trans hTR)
    (IntervalC1.value (Zn A).2 kf) (IntervalC1.velocity (Zn A).2 kf)
  have hγbound :
      |Γr K - ((n : ℝ) / (R - K) - n * (R - K) / R ^ 2 + IntervalC1.value (Zn A).2 kf)| +
        (1 + K)⁻¹ * |deriv Γr K -
          ((n : ℝ) / (R - K) ^ 2 + n / R ^ 2 + IntervalC1.velocity (Zn A).2 kf)| ≤ 1 / R ^ 2 := by
    rw [hmag.1, hmag.2]
    exact (hpoint kf).2.trans hpow
  have hfour := four_coordinate_comparison (b := 1 + K) (D := 2) (R := R ^ 2)
    (a := Φr K - IntervalC1.value (Zn A).1 kf)
    (ap := deriv Φr K - IntervalC1.velocity (Zn A).1 kf)
    (g := Γr K - ((n : ℝ) / (R - K) - n * (R - K) / R ^ 2 + IntervalC1.value (Zn A).2 kf))
    (gp := deriv Γr K - ((n : ℝ) / (R - K) ^ 2 + n / R ^ 2 + IntervalC1.velocity (Zn A).2 kf))
    (by linarith only [hK1]) (by convert add_le_add hφbound hγbound using 1 <;> ring)
  have hphysnorm :
      ‖(![Φr K, Γr K, -deriv Φr K, -deriv Γr K] : Fin 4 → ℝ) - Θn A‖ ≤
        (1 + K) * 2 / R ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (mul_nonneg (by linarith only [hK1]) (by norm_num)) (sq_nonneg R))).mpr ?_
    intro i
    fin_cases i
    · exact hfour.1
    · exact hfour.2.2.1
    · change |-deriv Φr K - -IntervalC1.velocity (Zn A).1 kf| ≤ _
      rw [neg_sub_neg, abs_sub_comm]
      exact hfour.2.1
    · change |-deriv Γr K - -((n : ℝ) / (R - K) ^ 2 + n / R ^ 2 +
        IntervalC1.velocity (Zn A).2 kf)| ≤ _
      rw [neg_sub_neg, abs_sub_comm]
      exact hfour.2.2.2
  have hreflect : Φr = (fun η => Φ (-η)) ∧ Γr = (fun η => Γ (-η)) := by
    constructor <;> funext η <;> simp only [Φr, Φ, Γr, Γ, sub_eq_add_neg]
  simp only [hreflect.1, hreflect.2, deriv_comp_neg, neg_neg] at hphysnorm
  have hR1 : 1 ≤ R := hK1.trans (hKT.trans hTR).le
  have hscale : (1 + K) * 2 / R ^ 2 ≤ (1 + K) * 2 / R :=
    div_le_div_of_nonneg_left (by linarith only [hK1]) (zero_lt_one.trans_le hR1)
      (by nlinarith only [hR1])
  calc
    ‖(![Φ (-K), Γ (-K), deriv Φ (-K), deriv Γ (-K)] : Fin 4 → ℝ) - Θ β A‖ ≤
        ‖(![Φ (-K), Γ (-K), deriv Φ (-K), deriv Γ (-K)] : Fin 4 → ℝ) - Θn A‖ +
          ‖Θn A - Θ β A‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 + K) * 2 / R + Ccmp / R := add_le_add (hphysnorm.trans hscale) hcmp
    _ = ((1 + K) * 2 + Ccmp) / R := (add_div _ _ _).symm

end GiantVortex.NonlinearLeft
end
