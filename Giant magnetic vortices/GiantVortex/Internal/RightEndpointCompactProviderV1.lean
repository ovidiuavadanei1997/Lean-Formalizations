module

public import GiantVortex.RadialLocalLimitWeakSigns
public import GiantVortex.InterfaceRightEndpointClassification
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Provider for the exact Lemma 4.6 telescope. All inherited signs are
produced from the actual radial family and its genuine local jet limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem right_endpoint_compact_v1 :
    ∀ β : Ioi (0 : ℝ), ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property (hU j) (hmin j)
      let Φn : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γn : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ Φ Γ : ℝ → ℝ, ContDiff ℝ 2 Φ → ContDiff ℝ 2 Γ →
      (∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, k ≤ 2 →
        TendstoUniformlyOn (fun j => iteratedDeriv k (Φn j)) (iteratedDeriv k Φ) atTop (Icc (-M) M) ∧
        TendstoUniformlyOn (fun j => iteratedDeriv k (Γn j)) (iteratedDeriv k Γ) atTop (Icc (-M) M)) →
      (∀ y, deriv (deriv Φ) y = Γ y ^ 2 * Φ y + (β : ℝ) * Φ y * (Φ y ^ 2 - 1)) →
      (∀ y, deriv (deriv Γ) y = 2 * Γ y * Φ y ^ 2) →
      Tendsto Φ atBot (𝓝 0) →
      Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) →
      (∀ y, 0 ≤ Φ y ∧ Φ y ≤ 1 ∧ 0 ≤ deriv Φ y ∧ 0 ≤ Γ y ∧ deriv Γ y ≤ 0) ∧
      Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) :=
by
  intro β n hn hninf U hU hmin
  dsimp only
  intro Φ Γ hΦ hΓ hconv hΦeq hΓeq hΦleft hΓleft
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property (hU j) (hmin j)
  have hΦlim : ∀ y, Tendsto (fun j => (U j).1 (R j + y)) atTop (𝓝 (Φ y)) := fun y => by
    simpa only [iteratedDeriv_zero] using
      ((hconv |y| (abs_nonneg y) 0 (by decide)).1.tendsto_at ⟨neg_abs_le y, le_abs_self y⟩)
  have hΦdlim : ∀ y, Tendsto (fun j => deriv (fun t => (U j).1 (R j + t)) y) atTop (𝓝 (deriv Φ y)) := fun y => by
    simpa only [iteratedDeriv_one] using
      ((hconv |y| (abs_nonneg y) 1 (by decide)).1.tendsto_at ⟨neg_abs_le y, le_abs_self y⟩)
  have hΓlim : ∀ y, Tendsto (fun j => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)) atTop (𝓝 (Γ y)) := fun y => by
    simpa only [iteratedDeriv_zero] using
      ((hconv |y| (abs_nonneg y) 0 (by decide)).2.tendsto_at ⟨neg_abs_le y, le_abs_self y⟩)
  have hΓdlim : ∀ y, Tendsto (fun j => deriv (fun t => (n j : ℝ) / (R j + t) * (U j).2 (R j + t)) y) atTop (𝓝 (deriv Γ y)) := fun y => by
    simpa only [iteratedDeriv_one] using
      ((hconv |y| (abs_nonneg y) 1 (by decide)).2.tendsto_at ⟨neg_abs_le y, le_abs_self y⟩)
  have hsigns := RadialLimit.weak_signs_of_radial_local_limit n hn hninf (fun _ => (β : ℝ))
    (fun _ => β.property) β β.property.le (fun _ => le_rfl) U hU hmin Φ Γ hΦlim hΦdlim hΓlim hΓdlim
  have hright := InterfaceEndpoint.right_limits_of_interface_equations β.property hΦ hΓ hΦeq hΓeq
    (fun y => (hsigns y).1) (fun y => (hsigns y).2.1) (fun y => (hsigns y).2.2.1)
    (fun y => (hsigns y).2.2.2.1) (fun y => (hsigns y).2.2.2.2) hΦleft hΓleft
  exact ⟨hsigns, hright.1, hright.2.1⟩

end GiantVortex.Internal
end
