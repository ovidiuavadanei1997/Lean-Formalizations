module

public import GiantVortex.RightTailEquation
public import GiantVortex.RightTailImplicitFamily
import Mathlib.Tactic.Linarith

/-! A common ball in the original weighted space. The parameter domain is
the Euclidean open unit disk in the two amplitude deviations. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

@[expose] def disk : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1}

/-- Operator norm of the derivative in the tail variable. -/
@[expose] def derivativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (u : E) (κ : ℝ) : Prop := ‖fderiv ℝ T u‖ ≤ κ

/-- Joint regularity of the actual map, its contraction bound, and uniqueness
of the solution of the integral equations in the original ball. -/
@[expose] def family (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ))
    (r : Option ℝ) (a : ℝ × ℝ) (b κ : ℝ) : Prop :=
  ∃ P : (ℝ × ℝ) × ExteriorC2Space β K → ExteriorC2Space β K,
    ContDiff ℝ 2 P ∧
    (∀ z u v, volterra r (a + z) u v ↔ P (z,u) = v) ∧
    (∀ z ∈ disk, ∀ u, ‖u‖ ≤ b → ‖P (z,u)‖ ≤ b) ∧
    (∀ z ∈ disk, ∀ u v, ‖u‖ ≤ b → ‖v‖ ≤ b →
      ‖P (z,u) - P (z,v)‖ ≤ κ * ‖u - v‖) ∧
    (∀ z ∈ disk, ∀ u, ‖u‖ < b → derivativeBound (fun v => P (z,v)) u κ) ∧
    ∃ U : ℝ × ℝ → ExteriorC2Space β K, ContDiffOn ℝ 2 U disk ∧
      ∀ z ∈ disk, ‖U z‖ ≤ b / 2 ∧ P (z,U z) = U z ∧ volterra r (a+z) (U z) (U z) ∧
        ∀ v, ‖v‖ ≤ b → volterra r (a+z) v v → v = U z

theorem family_of_bounds {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}
    {r : Option ℝ} {a : ℝ × ℝ} {b κ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hs : κ ≤ 1/3)
    {P : (ℝ × ℝ) × ExteriorC2Space β K → ExteriorC2Space β K}
    (hP : ContDiff ℝ 2 P) (hV : ∀ z u, volterra r (a+z) u (P (z,u)))
    (h₀ : ∀ z ∈ disk, ‖P (z,0)‖ ≤ b/3)
    (hl : ∀ z ∈ disk, ∀ u v, ‖u‖ ≤ b → ‖v‖ ≤ b →
      ‖P (z,u) - P (z,v)‖ ≤ κ * ‖u-v‖) : family β K r a b κ := by
  have ht := fun z hz u v hu hv => (hl z hz u v hu hv).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hi (z u v) : volterra r (a+z) u v ↔ P (z,u) = v :=
    ⟨fun hv => volterra_unique (hV z u) hv, fun he => he ▸ hV z u⟩
  obtain ⟨U, hU, hu⟩ := exists_contDiffOn_two_ball_family hP hb h₀ ht
  refine ⟨P, hP, hi, ?_, hl, ?_, U, hU, ?_⟩
  · intro z hz u hu'
    have h := ht z hz u 0 hu' ((norm_zero).trans_le hb.le)
    rw [sub_zero] at h
    have hn := (norm_sub_norm_le (P (z,u)) (P (z,0))).trans h
    linarith only [hn, h₀ z hz, hu', hb]
  · intro z hz u hu'
    have hD : ContDiff ℝ 2 (fun v => P (z,v)) :=
      hP.comp (contDiff_const.prodMk contDiff_id)
    apply ((hD.differentiable (by norm_num)) u).hasFDerivAt.le_of_lip' hκ
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu'] with v hv
    exact hl z hz v u (le_of_lt hv) hu'.le
  · intro z hz
    obtain ⟨hb', hf, huniq⟩ := hu z hz
    exact ⟨hb', hf, (hi _ _ _).mpr hf, fun v hv he => huniq v hv ((hi _ _ _).mp he)⟩

end GiantVortex.RightTail
end
