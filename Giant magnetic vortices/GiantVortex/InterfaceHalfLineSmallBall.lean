module

public import GiantVortex.InterfaceHalfLineGaussianJets
public import GiantVortex.HalfLineGaussianDecay

/-! Uniform physical-orbit membership in any sufficiently weak original
Gaussian ball, with the cutoff chosen after its prescribed radius. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_reflected_orbit_small_ball
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ c : ℝ, c ≤ d → ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK,hK₀]
      let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
        (HalfLineGaussian.derivativeWeight ha c p)
      ∀ β ∈ J, ∃ φ g : E,
        (∀ x : Ici K,
          HalfLineC1.value φ x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
          HalfLineC1.velocity φ x = -deriv (interfaceOrbit β).1 (-(x:ℝ)) ∧
          HalfLineC1.value g x = (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)*(x:ℝ) ∧
          HalfLineC1.velocity g x = -deriv (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)) ∧
        ‖φ‖+‖g‖ ≤ ε*(1+K)^(-p) := by
  obtain ⟨d,A,hd,hA,hjets⟩ := exists_uniform_reflected_orbit_jets J hJ hp
  refine ⟨d,hd,?_⟩
  intro ε hε
  have ht : Tendsto (fun x : ℝ => 4*A*Real.exp (-d*x^2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul,zero_pow (by norm_num : 2 ≠ 0),sub_zero,mul_zero] using
      (HalfLineGaussian.tendsto_weight_zero hd (le_refl (0:ℝ)) 0).const_mul (4*A)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨max 1 T,le_max_left _ _,?_⟩
  intro c hcd K hK ha E β hβ
  obtain ⟨φ,g,hcoords,hn⟩ := hjets c hcd K ((le_max_left _ _).trans hK) β hβ
  exact ⟨φ,g,hcoords,hn.trans (mul_le_mul_of_nonneg_right
    (hT K ((le_max_right _ _).trans hK)).le
      (Real.rpow_nonneg (by linarith only [ha]) _))⟩

end GiantVortex.NonlinearLeft
end
