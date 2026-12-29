module

public import GiantVortex.ActualNonlinearLeftTraceComparisons
public import GiantVortex.ActualHalfLinePhysicalPhase
public import GiantVortex.ActualHalfLineTangentLine
public import GiantVortex.HalfLineWeightedJetBasic
public import GiantVortex.Frozen.HalfLineGaussianDerivativeWeightV1
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal

set_option backward.isDefEq.respectTransparency false in
/-- The complete nonlinear left chart, with its original Gaussian uniqueness
ball distinguished from the weaker Gaussian rate in the output estimates.
Ambient parameter maps are used only on the displayed closed parameter sets.
The local solution predicates below are the literal ODE/boundary/ball classes. -/
theorem nonlinear_left_trace_chart_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall cOut ε : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cOut ∧ cOut < cBall ∧ 0 < ε ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let w₀ := HalfLineGaussian.weight ha cBall p
              let w₁ := HalfLineGaussian.derivativeWeight ha cBall p
              let State := WithLp 1 ((HalfLineC1.Jet K w₀ w₁) × (HalfLineC1.Jet K w₀ w₁))
              let k : Ici K := ⟨K, le_rfl⟩
              let r := ε * (1 + K) ^ (-p)
              let Cph : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
              let I : J → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              let φ : State → Ici K → ℝ := fun z x => HalfLineC1.value z.fst x
              let φp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.fst x
              let g : State → Ici K → ℝ := fun z x => HalfLineC1.value z.snd x
              let gp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.snd x
              let γ : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) * x + g z x
              let γp : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) + gp z x
              let Sol : J → ℝ → State → Prop := fun β C z =>
                ‖z‖ ≤ r ∧ φ z k = C ∧
                (∃ v q : ℝ → ℝ,
                  (∀ x : Ici K, v x = φp z x ∧ q x = γp β z x) ∧
                  (∀ x : Ici K,
                    HasDerivWithinAt v
                      (((γ β z x) ^ 2 - (β.val : ℝ)) * φ z x + (β.val : ℝ) * (φ z x) ^ 3)
                      (Ici K) (x : ℝ) ∧
                    HasDerivWithinAt q (2 * γ β z x * (φ z x) ^ 2) (Ici K) (x : ℝ))) ∧
                Tendsto (φ z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (g z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (gp z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0)
              let θ : J → State → (Fin 4 → ℝ) := fun β z =>
                ![φ z k, γ β z k, -φp z k, -γp β z k]
              let dθ : State → (Fin 4 → ℝ) := fun z => ![φ z k, g z k, -φp z k, -gp z k]
              let leftData : Ioo (0 : ℝ) 4 → Set (Fin 4 → ℝ) := fun β =>
                {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
                  InterfaceJacobiSolution β U ∧
                  (∃ A : ℝ,
                    Tendsto (fun y : ℝ => U.1 y /
                      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
                        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
                  Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
                  z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
              ∃ Z dZ : J → ℝ → State,
                (∀ β : J,
                  ContDiffOn ℝ 1 (Z β) (I β) ∧ ContinuousOn (dZ β) (I β) ∧
                  (∀ C ∈ I β,
                    0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β) C ∧
                    HasDerivWithinAt (fun t => θ β (Z β t)) (dθ (dZ β C)) (I β) C ∧
                    Sol β C (Z β C) ∧ (∀ z : State, Sol β C z → z = Z β C))) ∧
                ContinuousOn (fun t : J × ℝ => θ t.1 (Z t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                ContinuousOn (fun t : J × ℝ => dθ (dZ t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                (∀ β : J,
                  (∀ x : Ici K,
                    φ (Z β (Cph β)) x = (interfaceOrbit β.val).1 (-(x : ℝ)) ∧
                    γ β (Z β (Cph β)) x = (interfaceOrbit β.val).2 (-(x : ℝ))) ∧
                  Set.range (fun t : ℝ => t • dθ (dZ β (Cph β))) = leftData β.val) ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Ccmp Cparam : ℝ, 0 < Ccmp ∧ 0 < Cparam ∧
                    ∃ N : ℕ, ∃ hN : 2 ≤ N,
                      (∀ β : J, ∀ C ∈ I β, ∀ x : Ici K,
                        |φ (dZ β C) x| + |g (dZ β C) x| + (1 + (x : ℝ))⁻¹ *
                          (|φp (dZ β C) x| + |gp (dZ β C) x|) ≤
                          Cparam * HalfLineGaussian.weight ha cOut p x) ∧
                      ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
                        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
                        ∀ hmin : (∀ V, RadialAdmissible n β.val V →
                          radialEnergy n β.val U ≤ radialEnergy n β.val V),
                          let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
                          let Λ := Clog * Real.sqrt (Real.log R)
                          let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                          let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                          let P : ℝ → ℝ := fun η => Γ₀ η - Real.sqrt (β.val : ℝ) * η
                          let Pp : ℝ → ℝ := fun η => Γ₀p η - Real.sqrt (β.val : ℝ)
                          let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β.val : ℝ) - 1 / (4 * (R - η) ^ 2)
                          ∃ hKΛ : K < Λ, ∃ hΛR : Λ < R, 2 * Λ < R - 1 ∧
                            let hKR : K < R := hKΛ.trans hΛR
                            ∃ D E : C(Ico K R, ℝ),
                              D ⟨K, le_rfl, hKR⟩ = 1 ∧ (∀ x : Ico K R, 0 < D x) ∧
                              (∃ a : ℝ, 0 < a ∧
                                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                              ∃ d dp : ℝ → ℝ,
                                (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                                let FinState := (IntervalC1.Jet K Λ) × (IntervalC1.Jet K Λ)
                                let kf : Icc K Λ := ⟨K, le_rfl, hKΛ.le⟩
                                let lf : Icc K Λ := ⟨Λ, hKΛ.le, le_rfl⟩
                                let φn : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.1 x
                                let φnp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.1 x
                                let H : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.2 x
                                let Hp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.2 x
                                let γn : FinState → Icc K Λ → ℝ := fun z x => Γ₀ x + H z x
                                let γnp : FinState → Icc K Λ → ℝ := fun z x => Γ₀p x + Hp z x
                                let Soln : ℝ → FinState → Prop := fun C z =>
                                  IntervalGaussian.jetNorm ha cBall p z.1 +
                                    IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φn z kf = C ∧
                                  (∃ v q : ℝ → ℝ,
                                    (∀ x : Icc K Λ, v x = φnp z x ∧ q x = γnp z x) ∧
                                    (∀ x : Icc K Λ,
                                      HasDerivWithinAt v
                                        (φnp z x / (R - x) + ((γn z x) ^ 2 - (β.val : ℝ)) * φn z x +
                                          (β.val : ℝ) * (φn z x) ^ 3) (Icc K Λ) (x : ℝ) ∧
                                      HasDerivWithinAt q
                                        (γnp z x / (R - x) + γn z x / (R - x) ^ 2 +
                                          2 * γn z x * (φn z x) ^ 2) (Icc K Λ) (x : ℝ))) ∧
                                  (Real.sqrt (R - Λ) * φn z lf) * dp Λ -
                                    (Real.sqrt (R - Λ) * φnp z lf -
                                      φn z lf / (2 * Real.sqrt (R - Λ))) * d Λ = 0 ∧
                                  H z lf = 0 ∧ Hp z lf = 0
                                let θn : FinState → (Fin 4 → ℝ) := fun z =>
                                  ![φn z kf, γn z kf, -φnp z kf, -γnp z kf]
                                ∃ Zn : ℝ → FinState,
                                  ContDiffOn ℝ 1 Zn (I β) ∧
                                  (∀ C ∈ I β,
                                    Soln C (Zn C) ∧ (∀ z : FinState, Soln C z → z = Zn C) ∧
                                    |φnp (Zn C) kf / C - φp (Z β C) k / C| ≤ Ccmp / R ∧
                                    (∀ x : Icc K Λ,
                                      let xh : Ici K := ⟨(x : ℝ), x.property.1⟩
                                      |φn (Zn C) x - φ (Z β C) xh| + (1 + (x : ℝ))⁻¹ *
                                        |φnp (Zn C) x - φp (Z β C) xh| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh ∧
                                      |γn (Zn C) x - γ β (Z β C) xh - P x| + (1 + (x : ℝ))⁻¹ *
                                        |γnp (Zn C) x - γp β (Z β C) xh - Pp x| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh)) ∧
                                  (⨆ C : I β, ‖θn (Zn C.val) - θ β (Z β C.val)‖) ≤ Ccmp / R :=
by
  intro J hJ hJo p hp
  obtain ⟨c,Clog₀,Cder,hc,_hcβ,hClog₀,hCder,hfamily⟩ :=
    NonlinearLeft.exists_actual_uniformly_compared_boundary_charts J hJ hJo hp
  obtain ⟨Kb,hKb,hcharts⟩ := hfamily 1 zero_lt_one
  obtain ⟨Kp,hKp,hphase⟩ := NonlinearLeft.exists_uniform_physical_phase_agreement J hJ hc hp zero_lt_one
  obtain ⟨Kt,hKt,htangent⟩ := NonlinearLeft.exists_uniform_physical_tangent_line J hJ hc hp zero_lt_one
  let K₀ := max Kb (max Kp Kt)
  have hK₀ : 1 ≤ K₀ := hKb.trans (le_max_left _ _)
  refine ⟨K₀,hK₀,Clog₀,hClog₀,1/2,c,c/2,1,by norm_num,by norm_num,
    half_pos hc,half_lt_self hc,zero_lt_one,?_⟩
  intro K hK ha w₀ w₁ State k r Cph I φ φp g gp γ γp Sol θ dθ leftData
  have hb : Kb ≤ K := (le_max_left _ _).trans hK
  have hpK : Kp ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have htK : Kt ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨Z,dZ,hlim,hZjoint,hDjoint,hfinite⟩ := hcharts K hb
  have hI (β : J) : I β = {C : ℝ | |C-Cph β| ≤ Cph β/2} := by
    simp only [I,one_div_mul_eq_div]
  refine ⟨Z,dZ,?_,?_,?_,?_,?_⟩
  · intro β
    refine ⟨?_,?_,?_⟩
    · simpa only [hI] using (hlim β).1
    · simpa only [hI] using (hlim β).2.1
    intro C hC
    rw [hI] at hC
    obtain ⟨hpos,hD,hθ,_hDn,_hDb,_hZn,hSol,huniq⟩ := (hlim β).2.2 C hC
    refine ⟨hpos,?_,?_,hSol,huniq⟩
    · simpa only [hI] using hD
    · simpa only [hI,HalfLineC1.leftTraceCLM_apply] using hθ
  · simpa only [hI] using hZjoint
  · simpa only [hI,HalfLineC1.leftTraceCLM_apply] using hDjoint
  · intro β
    have hph : 0 < Cph β := ((interfaceOrbit_characterization β.val).2.1 (-K)).1
    have hCph : |Cph β-Cph β| ≤ Cph β/2 := by
      rw [sub_self,abs_zero]
      exact half_pos hph |>.le
    obtain ⟨_hpos,hD,_hθ,_hDn,_hDb,hZn,hSol,_huniq⟩ := (hlim β).2.2 (Cph β) hCph
    have hphysical := hphase K hpK β.val β.property (Z β (Cph β)).fst (Z β (Cph β)).snd
      (by simpa only [WithLp.prod_norm_eq_of_L1] using hSol.1) hSol.2.1 hSol.2.2.1
    have hvalues : ∀ x : Ici K,
        φ (Z β (Cph β)) x = (interfaceOrbit β.val).1 (-(x:ℝ)) ∧
        γ β (Z β (Cph β)) x = (interfaceOrbit β.val).2 (-(x:ℝ)) :=
      fun x => ⟨(hphysical x).1,(hphysical x).2.1⟩
    refine ⟨hvalues,?_⟩
    have ht := htangent K htK β.val β.property (Z β) (dZ β (Cph β)) hD hZn
      (fun C hC => ⟨((hlim β).2.2 C hC).2.2.2.2.2.2.1.2.1,
        ((hlim β).2.2 C hC).2.2.2.2.2.2.1.2.2.1⟩) hvalues
    simpa only [HalfLineC1.leftTraceCLM_apply] using ht
  · intro Clog hClog
    obtain ⟨Ccmp,hCcmp,N,hN,hactual⟩ := hfinite Clog hClog
    have hK1 : 1 ≤ K := hK₀.trans hK
    refine ⟨Ccmp,Cder*(1+K)^(-p),hCcmp,
      mul_pos hCder (Real.rpow_pos_of_pos (by linarith only [hK1]) _),N,hN,?_,?_⟩
    · intro β C hC x
      rw [hI] at hC
      exact ((hlim β).2.2 C hC).2.2.2.2.1 x
    intro β n hn U hU hmin R Λ Γ₀ Γ₀p P Pp V₀
    obtain ⟨hKL,hLR,hgeom,D,E,d,dp,hDK,hvalues,hjets,hFrob,Zn,hZs,hZ,_hSup⟩ :=
      hactual β.val β.property n hn U hU hmin
    refine ⟨hKL,hLR,hgeom,D,E,hDK,(fun x => (hjets x).1),hFrob,d,dp,hvalues,
      (fun x => (hjets x).2),?_⟩
    intro FinState kf lf φn φnp H Hp γn γnp Soln θn
    refine ⟨Zn,?_,?_,?_⟩
    · simpa only [hI] using hZs
    · intro C hC
      rw [hI] at hC
      obtain ⟨_hnorm,hSoln,huniq,hcompare,hslope,_htrace⟩ := hZ C hC
      refine ⟨hSoln,huniq,hslope,?_⟩
      intro x xh
      have hi : 0 ≤ (1+(x:ℝ))⁻¹ := inv_nonneg.mpr (by linarith only [hK1,x.property.1])
      have hh : |φn (Zn C) x-φ (Z β C) xh|+(1+(x:ℝ))⁻¹*|φnp (Zn C) x-φp (Z β C) xh|+
          |H (Zn C) x-g (Z β C) xh|+(1+(x:ℝ))⁻¹*|Hp (Zn C) x-gp (Z β C) xh| ≤
          Ccmp/R*HalfLineGaussian.weight ha (c/2) p xh := hcompare x
      refine ⟨?_,?_⟩
      · linarith only [hh,abs_nonneg (H (Zn C) x-g (Z β C) xh),
          mul_nonneg hi (abs_nonneg (Hp (Zn C) x-gp (Z β C) xh))]
      · rw [show γn (Zn C) x-γ β (Z β C) xh-P x = H (Zn C) x-g (Z β C) xh by
            dsimp only [γn,γ,P,xh]; ring,
          show γnp (Zn C) x-γp β (Z β C) xh-Pp x = Hp (Zn C) x-gp (Z β C) xh by
            dsimp only [γnp,γp,Pp]; ring]
        linarith only [hh,abs_nonneg (φn (Zn C) x-φ (Z β C) xh),
          mul_nonneg hi (abs_nonneg (φnp (Zn C) x-φp (Z β C) xh))]
    · let : Nonempty (I β) := ⟨⟨Cph β,by
          rw [hI]
          change |Cph β-Cph β| ≤ Cph β/2
          rw [sub_self,abs_zero]
          exact (half_pos (((interfaceOrbit_characterization β.val).2.1 (-K)).1)).le⟩⟩
      apply ciSup_le
      intro C
      have hC : |(C:ℝ)-Cph β| ≤ Cph β/2 := by
        simpa only [I,mem_ofPred_eq,one_div_mul_eq_div] using C.property
      exact (hZ C.val hC).2.2.2.2.2

end GiantVortex.Internal
end
