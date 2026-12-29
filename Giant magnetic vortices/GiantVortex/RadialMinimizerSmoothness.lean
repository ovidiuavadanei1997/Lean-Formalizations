module

public import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.Linarith

/-! Bootstrap of the regular radial equations away from the singular origin. -/

public section
open Set
open scoped ContDiff
namespace GiantVortex.RadialVariation

theorem contDiffOn_nat_succ_of_deriv {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (k : ℕ) (hf : DifferentiableOn ℝ f s) (hd : ContDiffOn ℝ k (deriv f) s) :
    ContDiffOn ℝ (k + 1 : ℕ) f s := by
  rw [Nat.cast_add, Nat.cast_one]
  exact (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨hf, by simp, hd⟩

theorem smooth_of_radial_equations {φ a : ℝ → ℝ} {n β : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (heq : ∀ x ∈ Ioi (0 : ℝ),
      deriv (deriv φ) x + x⁻¹ * deriv φ x = n ^ 2 / x ^ 2 * a x ^ 2 * φ x + β * φ x * (φ x ^ 2 - 1) ∧
      deriv (deriv a) x - x⁻¹ * deriv a x = 2 * a x * φ x ^ 2) :
    ContDiffOn ℝ ∞ φ (Ioi 0) ∧ ContDiffOn ℝ ∞ a (Ioi 0) := by
  have hφ' : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
    hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have ha' : ContDiffOn ℝ 1 (deriv a) (Ioi 0) :=
    ha.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hnz : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun _ hx => ne_of_gt hx
  have hall : ∀ k : ℕ, ContDiffOn ℝ k φ (Ioi 0) ∧ ContDiffOn ℝ k (deriv φ) (Ioi 0) ∧
      ContDiffOn ℝ k a (Ioi 0) ∧ ContDiffOn ℝ k (deriv a) (Ioi 0) := by
    intro k
    induction k with
    | zero => exact ⟨contDiffOn_zero.mpr hφ.continuousOn, contDiffOn_zero.mpr hφ'.continuousOn,
        contDiffOn_zero.mpr ha.continuousOn, contDiffOn_zero.mpr ha'.continuousOn⟩
    | succ k ih =>
      have hInv : ContDiffOn ℝ k (fun x : ℝ => x⁻¹) (Ioi 0) := contDiffOn_id.inv hnz
      have hscalar : ContDiffOn ℝ k (fun x : ℝ =>
          n ^ 2 / x ^ 2 * a x ^ 2 * φ x + β * φ x * (φ x ^ 2 - 1) - x⁻¹ * deriv φ x) (Ioi 0) :=
        ((((contDiffOn_const.div (contDiffOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hnz x hx))).mul
          (ih.2.2.1.pow 2)).mul ih.1).add
          ((contDiffOn_const.mul ih.1).mul ((ih.1.pow 2).sub contDiffOn_const))).sub (hInv.mul ih.2.1)
      have hmagnetic : ContDiffOn ℝ k (fun x : ℝ => x⁻¹ * deriv a x + 2 * a x * φ x ^ 2) (Ioi 0) :=
        (hInv.mul ih.2.2.2).add ((contDiffOn_const.mul ih.2.2.1).mul (ih.1.pow 2))
      exact ⟨contDiffOn_nat_succ_of_deriv isOpen_Ioi k (hφ.differentiableOn (by norm_num)) ih.2.1,
        contDiffOn_nat_succ_of_deriv isOpen_Ioi k hφ'.differentiableOn_one
          (hscalar.congr (fun x hx => by linarith only [(heq x hx).1])),
        contDiffOn_nat_succ_of_deriv isOpen_Ioi k (ha.differentiableOn (by norm_num)) ih.2.2.2,
        contDiffOn_nat_succ_of_deriv isOpen_Ioi k ha'.differentiableOn_one
          (hmagnetic.congr (fun x hx => by linarith only [(heq x hx).2]))⟩
  exact ⟨contDiffOn_infty.mpr (fun k => (hall k).1),
    contDiffOn_infty.mpr (fun k => (hall k).2.2.1)⟩

theorem smoothness_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ContDiffOn ℝ ∞ U.1 (Ioi 0) ∧ ContDiffOn ℝ ∞ U.2 (Ioi 0) := by
  obtain ⟨hφ, ha, heq⟩ := classical_equations_of_minimum hn hU hmin
  exact smooth_of_radial_equations hφ ha heq

end GiantVortex.RadialVariation
end
