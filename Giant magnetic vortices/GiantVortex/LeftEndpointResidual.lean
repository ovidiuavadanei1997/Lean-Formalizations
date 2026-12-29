module

public import GiantVortex.PhysicalLeftTraceFamily
public import GiantVortex.PhysicalLeftEndpointBound

/-! The projected left endpoint residual follows from one actual nonlinear
chart, the uniform Taylor remainder and tangent-line cancellation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem left_endpoint_residual_proof :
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
        ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ,
          (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Φ : ℝ → ℝ := fun y => U.1 (R + y)
                let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
                let Cminus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
                  Φ (-K) - (interfaceOrbit β).1 (-K),
                  Γ (-K) - (interfaceOrbit β).2 (-K),
                  deriv Φ (-K) - deriv (interfaceOrbit β).1 (-K),
                  deriv Γ (-K) - deriv (interfaceOrbit β).2 (-K)]
                Metric.infDist Cminus ((WithLp.toLp 2) '' leftData β K) ≤
                  C / R + ε n * ‖Cminus‖ :=
by
  intro leftData J hJ hJo
  obtain ⟨K₀, hK₀, hfamily⟩ := NonlinearLeft.exists_uniform_physical_left_trace_family J hJ hJo
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨c₀, hc₀, F, dF, hderiv, hjoint, hphase, hline, happ⟩ := hfamily K hK
  obtain ⟨C, hC, ε, hε, hεlim, N, hN, hbound⟩ :=
    NonlinearLeft.left_endpoint_bound_of_trace_family J hJ K c₀ hc₀ F dF
      (fun β : J => leftData β.val K) hderiv hjoint hphase hline happ
  refine ⟨C, hC, ε, hε, hεlim, N, hN, ?_⟩
  exact fun β hβ n hn U hU hmin => hbound ⟨β, hβ⟩ n hn U hU hmin

end GiantVortex
end
