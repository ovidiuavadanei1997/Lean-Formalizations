module

public import GiantVortex.RightTailCanonicalInput
public import GiantVortex.RightTailDifferentiatedRatios
public import GiantVortex.RightTailRelativeJets
public import GiantVortex.RightTailParameterBounds
public import GiantVortex.RightTailCoefficientContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional internal assembly from supplied global coefficients and actual
uniform additive jets. This module does not produce those coefficients or
assert the public root theorem. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailRelativeClosure

local notation "P" => Ioo (0 : ℝ) 4

private theorem smooth_leading_term (A mu : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => A * Real.exp (-mu * t)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Supplied positive leading coefficients and actual additive jets yield
all actual differentiated-profile ratios. -/
theorem ratios_of_additive_jets (G H : P → ℝ)
    (hpos : ∀ beta, 0 < G beta ∧ 0 < H beta)
    (hadd : ∀ J : Set P, IsCompact (closure J) →
      ∃ kappa : ℝ, 0 < kappa ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ beta ∈ J, ∀ y ≥ 1,
          |iteratedDeriv k (fun t => (interfaceOrbit beta).2 t -
            G beta * Real.exp (-Real.sqrt 2 * t)) y| ≤
              C * Real.exp (-(Real.sqrt 2 + kappa) * y) ∧
          |iteratedDeriv k (fun t => (1 - (interfaceOrbit beta).1 t) -
            H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
              C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y)) :
    ∀ beta : P, ∀ k : ℕ,
      Tendsto (fun y : ℝ => iteratedDeriv k (interfaceOrbit beta).2 y /
        ((-Real.sqrt (2 : ℝ)) ^ k * G beta * Real.exp (-Real.sqrt (2 : ℝ) * y)))
        atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun y : ℝ => iteratedDeriv k (fun t => 1 - (interfaceOrbit beta).1 t) y /
        ((-Real.sqrt (2 * (beta : ℝ))) ^ k * H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * y)))
        atTop (𝓝 (1 : ℝ)) := by
  intro beta
  have hsingle : IsCompact (closure ({beta} : Set P)) := by
    simpa only [closure_singleton] using (isCompact_singleton : IsCompact ({beta} : Set P))
  obtain ⟨kappa, hk, hb⟩ := hadd {beta} hsingle
  have hGbound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |iteratedDeriv k (fun t => (interfaceOrbit beta).2 t - G beta * Real.exp (-Real.sqrt 2 * t)) y| ≤
        C * Real.exp (-(Real.sqrt 2 + kappa) * y) := by
    intro k
    obtain ⟨C, hC, hc⟩ := hb k
    exact ⟨C, hC, fun y hy => (hc beta (mem_singleton beta) y hy).1⟩
  have hHbound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |iteratedDeriv k (fun t => (1 - (interfaceOrbit beta).1 t) - H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
        C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y) := by
    intro k
    obtain ⟨C, hC, hc⟩ := hb k
    exact ⟨C, hC, fun y hy => (hc beta (mem_singleton beta) y hy).2⟩
  have hG := RightTailDifferentiatedRatios.all_ratios_of_additive_jet_bounds
    (RightTailCanonicalInput.scalar_profiles_contDiff beta).2 (ne_of_gt (hpos beta).1)
    (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) hk hGbound
  have hH := RightTailDifferentiatedRatios.all_ratios_of_additive_jet_bounds
    (RightTailCanonicalInput.scalar_profiles_contDiff beta).1 (ne_of_gt (hpos beta).2)
    (ne_of_gt (RightTailParameterBounds.defect_rate_mem_interval beta).1) hk hHbound
  exact fun k => ⟨hG k, hH k⟩

/-- Positive continuous coefficients and actual additive jets give the
literal relative-remainder finite-jet estimate with one gap before all orders. -/
theorem relative_jets_of_additive_jets (G H : P → ℝ)
    (hpos : ∀ beta, 0 < G beta ∧ 0 < H beta) (hG : Continuous G) (hH : Continuous H)
    (hadd : ∀ J : Set P, IsCompact (closure J) →
      ∃ kappa : ℝ, 0 < kappa ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ beta ∈ J, ∀ y ≥ 1,
          |iteratedDeriv k (fun t => (interfaceOrbit beta).2 t -
            G beta * Real.exp (-Real.sqrt 2 * t)) y| ≤
              C * Real.exp (-(Real.sqrt 2 + kappa) * y) ∧
          |iteratedDeriv k (fun t => (1 - (interfaceOrbit beta).1 t) -
            H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
              C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y)) :
    ∀ J : Set P, IsCompact (closure J) →
      ∃ delta : ℝ, 0 < delta ∧ ∀ k : ℕ, ∃ C Y : ℝ, 0 < C ∧
        ∀ beta ∈ J, ∀ j : ℕ, j ≤ k → ∀ y : ℝ, Y ≤ y →
          |iteratedDeriv j (fun t => (interfaceOrbit beta).2 t /
            (G beta * Real.exp (-Real.sqrt (2 : ℝ) * t)) - 1) y| +
          |iteratedDeriv j (fun t => (1 - (interfaceOrbit beta).1 t) /
            (H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) - 1) y| ≤
              C * Real.exp (-delta * y) := by
  intro J hJ
  have hJJ : IsCompact (closure (closure J)) := by simpa only [closure_closure] using hJ
  obtain ⟨kappa, hk, hb⟩ := hadd (closure J) hJJ
  obtain ⟨amin, hamin, hmin⟩ := RightTailCoefficientContinuity.exists_common_positive_lower_bound
    hJ hG.continuousOn hH.continuousOn (fun beta _ => (hpos beta).1) (fun beta _ => (hpos beta).2)
  let wG : J → ℝ → ℝ := fun beta t => (interfaceOrbit (beta : P)).2 t -
    G (beta : P) * Real.exp (-Real.sqrt 2 * t)
  let wH : J → ℝ → ℝ := fun beta t => (1 - (interfaceOrbit (beta : P)).1 t) -
    H (beta : P) * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)
  let rhoG : J → ℝ → ℝ := fun beta t => (interfaceOrbit (beta : P)).2 t /
    (G (beta : P) * Real.exp (-Real.sqrt 2 * t)) - 1
  let rhoH : J → ℝ → ℝ := fun beta t => (1 - (interfaceOrbit (beta : P)).1 t) /
    (H (beta : P) * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) - 1
  let M : ℝ := 2 * Real.sqrt 2 + 1
  have hm : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hM : 1 ≤ M := by dsimp only [M];linarith only [hm]
  have hwG (beta : J) : ContDiff ℝ ∞ (wG beta) :=
    (RightTailCanonicalInput.scalar_profiles_contDiff (beta : P)).2.sub (smooth_leading_term _ _)
  have hwH (beta : J) : ContDiff ℝ ∞ (wH beta) :=
    (RightTailCanonicalInput.scalar_profiles_contDiff (beta : P)).1.sub (smooth_leading_term _ _)
  have hbG : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv j (wG beta) y| ≤ C * Real.exp (-(Real.sqrt 2 + kappa) * y) := by
    intro j
    obtain ⟨C, hC, hc⟩ := hb j
    exact ⟨C, hC, fun beta y hy => (hc (beta : P) (subset_closure beta.property) y hy).1⟩
  have hbH : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv j (wH beta) y| ≤ C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y) := by
    intro j
    obtain ⟨C, hC, hc⟩ := hb j
    exact ⟨C, hC, fun beta y hy => (hc (beta : P) (subset_closure beta.property) y hy).2⟩
  have hrelG := RightTailRelativeJets.exists_uniform_relative_jet_bound
    wG (fun _ => Real.sqrt 2) (fun beta => G (beta : P)) kappa M 1 amin hwG
    (fun _ => hm.le) (fun _ => by dsimp only [M];linarith only [hm]) hM hamin
    (fun beta => (hmin (beta : P) (subset_closure beta.property)).1) hbG
  have hrelH := RightTailRelativeJets.exists_uniform_relative_jet_bound
    wH (fun beta => Real.sqrt (2 * (beta : ℝ))) (fun beta => H (beta : P)) kappa M 1 amin hwH
    (fun beta => (RightTailParameterBounds.defect_rate_mem_interval (beta : P)).1.le)
    (fun beta => by
      have hu := (RightTailParameterBounds.defect_rate_mem_interval (beta : P)).2
      dsimp only [M]
      linarith only [hu]) hM hamin
    (fun beta => (hmin (beta : P) (subset_closure beta.property)).2) hbH
  have eqG (beta : J) : rhoG beta = fun t => Real.exp (Real.sqrt 2 * t) * wG beta t / G (beta : P) := by
    funext t
    exact RightTailRatioLimits.relative_error_eq_weighted_remainder (ne_of_gt (hpos (beta : P)).1)
  have eqH (beta : J) : rhoH beta = fun t => Real.exp (Real.sqrt (2 * (beta : ℝ)) * t) * wH beta t / H (beta : P) := by
    funext t
    exact RightTailRatioLimits.relative_error_eq_weighted_remainder (ne_of_gt (hpos (beta : P)).2)
  have hpair : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv j (rhoG beta) y| + |iteratedDeriv j (rhoH beta) y| ≤ C * Real.exp (-kappa * y) := by
    intro j
    obtain ⟨A, hA, ha⟩ := hrelG j
    obtain ⟨B, hB, hb⟩ := hrelH j
    refine ⟨A + B, add_pos hA hB, ?_⟩
    intro beta y hy
    rw [eqG, eqH]
    simpa only [add_mul] using add_le_add (ha beta y hy) (hb beta y hy)
  have hfinite := RightTailJetPropagation.exists_uniform_finite_bound
    (fun beta j y => |iteratedDeriv j (rhoG beta) y| + |iteratedDeriv j (rhoH beta) y|)
    (fun _ y => Real.exp (-kappa * y)) 1 (fun _ _ => (Real.exp_pos _).le) (by
      intro j
      obtain ⟨C, hC, hc⟩ := hpair j
      refine ⟨C, hC, ?_⟩
      intro beta y hy
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hc beta y hy)
  refine ⟨kappa / 2, half_pos hk, ?_⟩
  intro k
  obtain ⟨C, hC, hc⟩ := hfinite k
  refine ⟨C, 1, hC, ?_⟩
  intro beta hbeta j hj y hy
  have hh := hc ⟨beta, hbeta⟩ y hy j hj
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
  have he : Real.exp (-kappa * y) ≤ Real.exp (-(kappa / 2) * y) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (by linarith only [hy])
  exact hh.trans (mul_le_mul_of_nonneg_left he hC.le)

/-- Conditional internal assembly in the exact public conclusion shape.
The supplied coefficient and additive-jet hypotheses remain explicit. -/
theorem asymptotic_data_of_additive_jets (G H : P → ℝ)
    (hpos : ∀ beta, 0 < G beta ∧ 0 < H beta) (hG : Continuous G) (hH : Continuous H)
    (hadd : ∀ J : Set P, IsCompact (closure J) →
      ∃ kappa : ℝ, 0 < kappa ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ beta ∈ J, ∀ y ≥ 1,
          |iteratedDeriv k (fun t => (interfaceOrbit beta).2 t -
            G beta * Real.exp (-Real.sqrt 2 * t)) y| ≤
              C * Real.exp (-(Real.sqrt 2 + kappa) * y) ∧
          |iteratedDeriv k (fun t => (1 - (interfaceOrbit beta).1 t) -
            H beta * Real.exp (-Real.sqrt (2 * (beta : ℝ)) * t)) y| ≤
              C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y)) :
    ∃ G H : (Set.Ioo (0 : ℝ) 4) → ℝ,
      (∀ β : Set.Ioo (0 : ℝ) 4, 0 < G β ∧ 0 < H β) ∧
      Continuous G ∧ Continuous H ∧
      (∀ β : Set.Ioo (0 : ℝ) 4, ∀ k : ℕ,
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (interfaceOrbit β).2 y /
              ((-Real.sqrt (2 : ℝ)) ^ k * G β *
                Real.exp (-Real.sqrt (2 : ℝ) * y)))
          atTop (𝓝 (1 : ℝ)) ∧
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y /
              ((-Real.sqrt (2 * (β : ℝ))) ^ k * H β *
                Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)))
          atTop (𝓝 (1 : ℝ))) ∧
      (∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact (closure J) →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ k : ℕ, ∃ C Y : ℝ, 0 < C ∧
            ∀ β ∈ J, ∀ j : ℕ, j ≤ k → ∀ y : ℝ, Y ≤ y →
              |iteratedDeriv j
                  (fun t : ℝ =>
                    (interfaceOrbit β).2 t /
                      (G β * Real.exp (-Real.sqrt (2 : ℝ) * t)) - 1) y| +
                |iteratedDeriv j
                  (fun t : ℝ =>
                    (1 - (interfaceOrbit β).1 t) /
                      (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * t)) - 1) y| ≤
                C * Real.exp (-δ * y)) := by
  exact ⟨G, H, hpos, hG, hH, ratios_of_additive_jets G H hpos hadd,
    relative_jets_of_additive_jets G H hpos hG hH hadd⟩

end GiantVortex.RightTailRelativeClosure

end
