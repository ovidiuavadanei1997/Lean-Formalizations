module

public import GiantVortex.RadialScalarTurnProducer
import Mathlib.Tactic.Linarith

/-! Generic radial scalar monotonicity by the first-turn/decreasing-Q argument. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialScalarTurn

/-- The radial scalar equation, nonnegative profile, cap, and endpoint traces
exclude every negative derivative by the first-turn/no-return mechanism. -/
theorem deriv_nonneg_of_radial_equation
    {φ g : ℝ → ℝ} {β : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hφ0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r)
    (hcap : ∀ r ∈ Ioi (0 : ℝ), φ r ≤ 1)
    (horigin : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hinfinity : Tendsto φ atTop (𝓝 1))
    (hβ : 0 ≤ β) (hg : AntitoneOn g (Ioi 0))
    (heq : ∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv φ) r + r⁻¹ * deriv φ r =
        (g r + β * (φ r ^ 2 - 1)) * φ r) :
    ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv φ r := by
  intro x hx
  by_contra h
  obtain ⟨a, ha, haneg, hQa⟩ := exists_nonpos_turn_of_deriv_neg hφ hφ0 horigin hβ hg heq hx (lt_of_not_ge h)
  have hnegative : ∀ y ∈ Ici a, deriv φ y < 0 := fun y hy =>
    deriv_neg_on_Icc_of_nonpos_turn (b := y) ha hφ hφ0 hβ hg heq haneg hQa y ⟨hy, le_rfl⟩
  have hanti : StrictAntiOn φ (Ici a) := strictAntiOn_of_deriv_neg (convex_Ici a)
    (hφ.continuousOn.mono fun y hy => ha.trans_le hy)
    (fun y hy => hnegative y (interior_subset hy))
  have hdrop : φ (a + 1) < 1 := (hanti (le_refl a) (by simp) (by linarith)).trans_le (hcap a ha)
  have hlimit : 1 ≤ φ (a + 1) := le_of_tendsto hinfinity
    ((eventually_ge_atTop (a + 1)).mono fun y hy =>
      hanti.antitoneOn (by simp) (le_trans (by simp : a ≤ a + 1) hy) hy)
  exact (not_lt_of_ge hlimit) hdrop

end GiantVortex.RadialScalarTurn
end
