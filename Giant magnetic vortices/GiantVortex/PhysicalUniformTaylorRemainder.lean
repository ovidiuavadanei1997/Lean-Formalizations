module

public import GiantVortex.UniformTaylorRemainder
public import GiantVortex.UniformVanishingSequence
public import GiantVortex.RadialUniformBoundaryValues
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1

/-! One Taylor tolerance sequence for every coupling and every actual radial
minimizer. The supplied chart hypotheses are discharged by the same actual
nonlinear chart in the endpoint residual theorem. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_physical_taylor_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (K c₀ : ℝ) (hc₀ : 0 < c₀) (F dF : J → ℝ → E) :
    let a : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
    let I : J → Set ℝ := fun β => {C | |C - a β| ≤ c₀ * a β}
    (∀ β : J, ∀ C ∈ I β, HasDerivWithinAt (F β) (dF β C) (I β) C) →
    ContinuousOn (fun t : J × ℝ => dF t.1 t.2) {t | t.2 ∈ I t.1} →
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
          ∀ hmin : (∀ V, RadialAdmissible n β.val V →
            radialEnergy n β.val U ≤ radialEnergy n β.val V),
            let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
            U.1 (R - K) ∈ I β →
              ‖F β (U.1 (R - K)) - F β (a β) -
                (U.1 (R - K) - a β) • dF β (a β)‖ ≤
                  ε n * |U.1 (R - K) - a β| := by
  intro a I hderiv hjoint
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have ha : Continuous a :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hI (β : J) : I β = Icc (a β - c₀ * a β) (a β + c₀ * a β) := by
    simpa only [Metric.closedBall, Real.dist_eq] using
      (Real.closedBall_eq_Icc (x := a β) (r := c₀ * a β))
  have hTaylor := UniformTaylor.uniform_first_order_remainder a (fun β => c₀ * a β)
    ha (continuous_const.mul ha)
    (fun β => mul_pos hc₀ ((interfaceOrbit_characterization β.val).2.1 (-K)).1)
    F dF (by simpa only [hI] using hderiv) (by simpa only [hI] using hjoint)
  let P : ℕ → ℝ → Prop := fun n δ =>
    ∀ hn : 2 ≤ n, ∀ β : J, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      ∀ hU : RadialAdmissible n β.val U,
      ∀ hmin : (∀ V, RadialAdmissible n β.val V →
        radialEnergy n β.val U ≤ radialEnergy n β.val V),
        let R := radialMagneticRadius hn β.val.property.1 hU hmin
        U.1 (R - K) ∈ I β →
          ‖F β (U.1 (R - K)) - F β (a β) -
            (U.1 (R - K) - a β) • dF β (a β)‖ ≤ δ * |U.1 (R - K) - a β|
  have hmono : ∀ n ε δ, 0 ≤ ε → ε ≤ δ → P n ε → P n δ :=
    fun n ε δ _ hεδ hP hn β U hU hmin hx =>
      (hP hn β U hU hmin hx).trans
        (mul_le_mul_of_nonneg_right hεδ (abs_nonneg _))
  have hsmall : ∀ δ > 0, ∀ᶠ n in atTop, P n δ := by
    intro δ hδ
    obtain ⟨ρ, hρ, hlocal⟩ := hTaylor δ hδ
    obtain ⟨N, hN, hconv⟩ := RadialCompactness.exists_uniform_boundary_value_cutoff
      J hJ |K| (abs_nonneg K) ρ hρ
    refine (eventually_ge_atTop N).mono ?_
    intro n hn hn₂ β U hU hmin R hx
    have hb := hconv β n hn U hU hmin (-K)
      ⟨neg_le_neg (le_abs_self K), neg_le_abs K⟩
    apply hlocal β (U.1 (R - K)) ((hI β) ▸ hx)
    simpa only [a, R, sub_eq_add_neg] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hb
  obtain ⟨ε, hε, hεlim, hP⟩ :=
    UniformVanishing.exists_nonneg_tendsto_zero_eventually P hmono hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  refine ⟨ε, hε, hεlim, max 2 N, le_max_left _ _, ?_⟩
  exact fun β n hn U hU hmin =>
    hN n ((le_max_right _ _).trans hn) ((le_max_left _ _).trans hn) β U hU hmin

end GiantVortex.NonlinearLeft
end
