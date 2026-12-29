module

public import GiantVortex.InterfaceWKBPhysicalTailData
public import GiantVortex.InterfaceWKBPhysicalTailError

/-! The actual continuous tail coefficient with uniform quadratic value and
cubic inward logarithmic-derivative errors from the manuscript. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_physical_tail_estimates (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto (fun η : ℝ => (interfaceOrbit β).1 (-η) /
        (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (β : J) (η : ℝ), L₀ ≤ η →
          |(interfaceOrbit β).1 (-η) /
            (Ctail β * η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2)) - 1| ≤ C / η ^ 2 ∧
          |(-deriv (interfaceOrbit β).1 (-η)) / (interfaceOrbit β).1 (-η) -
            ((sqrt (β : ℝ) - 1) / (2 * η) - sqrt (β : ℝ) * η)| ≤ C / η ^ 3 := by
  obtain ⟨Ctail, hc, hlo, L₀, hL₀, C, hC, hdata⟩ := exists_uniform_physical_tail_data J hJ
  refine ⟨Ctail, hc, hlo, ?_, L₀, hL₀, C, hC, fun β η hη => ?_⟩
  · intro β
    have ht := ((hdata β).2.1).const_mul (Ctail β)
    apply (show Tendsto (fun η : ℝ => Ctail β * ((interfaceOrbit β).1 (-η) /
      (Ctail β * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2)))))
        atTop (𝓝 (Ctail β)) by simpa only [mul_one] using ht).congr
    intro η
    rw [← mul_div_assoc, mul_div_mul_left _ _ (hdata β).1.ne']
  · refine ⟨?_, ((hdata β).2.2 η hη).2⟩
    simpa only [mul_assoc] using actual_relative_tail_error β (zero_lt_one.trans_le hL₀)
      (hdata β).1 hC (hdata β).2.1
      (fun y hy => ((hdata β).2.2 y hy).1) (fun y hy => ((hdata β).2.2 y hy).2) hη

end GiantVortex.InterfaceWKB
end
