module

public import GiantVortex.RightTailCanonicalInput
public import GiantVortex.RightTailJetBounds
public import GiantVortex.InterfaceAllOrderRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual coarse canonical scalar jets and elementary jet-envelope adapters. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalJets

open RightTailCanonicalInput RightTailJetBounds
local notation "P" => Ioo (0 : ℝ) 4

/-- Per-order value bounds give a common bound for the two first jets. -/
theorem first_jet_bound {I : Type*} (f : I → ℝ → ℝ) (rate : I → ℝ) (Y : ℝ)
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-rate i * y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |f i y| + |deriv (f i) y| ≤ C * Real.exp (-rate i * y) := by
  obtain ⟨A, hA, ha⟩ := hb 0
  obtain ⟨B, hB, hb⟩ := hb 1
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro i y hy
  simpa only [iteratedDeriv_zero, iteratedDeriv_one, add_mul] using add_le_add (ha i y hy) (hb i y hy)

/-- Uniform coefficient bounds for a scalar constant plus a decaying smooth coefficient. -/
theorem constant_add_raw_bound {I : Type*} (f : I → ℝ → ℝ) (a p : I → ℝ)
    (Y M : ℝ) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, |a i| ≤ M) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-p i * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => a i + f i t) y| ≤ C := by
  have hc : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun _ : ℝ => a i) y| ≤ C * Real.exp (-(0 : ℝ) * y) := by
    intro j
    refine ⟨M + 1, by linarith only [hM], ?_⟩
    intro i y _hy
    rw [iteratedDeriv_const]
    split_ifs with h
    · simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using (ha i).trans (by linarith)
    · simp only [abs_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      linarith only [hM]
  have hraw := exists_uniform_bound_of_rate_le f p (fun _ => 0) Y hY hp hb
  have hs := exists_uniform_sum_bound (fun i (_ : ℝ) => a i) f (fun _ => 0) Y
    (fun _ => contDiff_const) hf hc hraw
  simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hs

/-- The actual coupled equations propagate coarse first jets, and polynomial
Leibniz bounds give every perturbation-coefficient jet at the same rate. -/
theorem exists_uniform_coarse_jets (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (eta (beta : P)) y| +
          |iteratedDeriv k (interfaceOrbit (beta : P)).2 y| ≤ C * Real.exp (-c * y)) ∧
      (∀ k : ℕ, ∃ Q : ℝ, 0 < Q ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (qGauge (beta : P)) y| +
          |iteratedDeriv k (qDefect (beta : P)) y| ≤ Q * Real.exp (-c * y)) := by
  obtain ⟨c, C, Q, hc, hC, _hQ, hb⟩ := exists_uniform_coarse_scalar_bounds J hJ
  have hPhi (beta : J) : ContDiff ℝ ∞ (interfaceOrbit (beta : P)).1 := by
    have hU := orbit_solution (beta : P)
    exact (InterfaceSmoothness.contDiff_infty_profiles (beta : ℝ)
      (interfaceOrbit (beta : P)).1 (interfaceOrbit (beta : P)).2 hU.1 hU.2.1
      (fun y => ⟨hU.2.2.1 y, hU.2.2.2.1 y⟩)).1
  have hsEta (beta : J) := (scalar_profiles_contDiff (beta : P)).1
  have hsGamma (beta : J) := (scalar_profiles_contDiff (beta : P)).2
  have hpair := InterfaceAllOrderRight.exists_uniform_iterated_right_bound J
    (fun beta => (beta : ℝ)) (fun beta => (interfaceOrbit (beta : P)).1)
    (fun beta => (interfaceOrbit (beta : P)).2)
    (fun beta => ⟨(beta : P).property.1.le, (beta : P).property.2.le⟩) hPhi hsGamma
    (fun beta y => ⟨(orbit_solution (beta : P)).2.2.1 y, (orbit_solution (beta : P)).2.2.2.1 y⟩)
    c (2 * C) hc (by positivity) (by
      intro beta y hy
      have hg := (hb (beta : P) beta.property y hy).1
      have he := (hb (beta : P) beta.property y hy).2.1
      change |eta (beta : P) y| + |deriv (eta (beta : P)) y| +
        |(interfaceOrbit (beta : P)).2 y| + |deriv (interfaceOrbit (beta : P)).2 y| ≤ _
      linarith only [hg, he])
  have he : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv k (eta (beta : P)) y| ≤ A * Real.exp (-c * y) := by
    intro k
    obtain ⟨A, hA, ha⟩ := hpair k
    exact ⟨A, hA, fun beta y hy => (le_add_of_nonneg_right
      (abs_nonneg (iteratedDeriv k (interfaceOrbit (beta : P)).2 y))).trans (ha beta y hy)⟩
  have hg : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv k (interfaceOrbit (beta : P)).2 y| ≤ A * Real.exp (-c * y) := by
    intro k
    obtain ⟨A, hA, ha⟩ := hpair k
    refine ⟨A, hA, ?_⟩
    intro beta y hy
    have ht : |iteratedDeriv k (eta (beta : P)) y| +
        |iteratedDeriv k (interfaceOrbit (beta : P)).2 y| ≤ A * Real.exp (-c * y) := ha beta y hy
    linarith only [ht, abs_nonneg (iteratedDeriv k (eta (beta : P)) y)]
  have he2 := exists_uniform_product_bound (fun beta : J => eta (beta : P))
    (fun beta : J => eta (beta : P)) (fun _ => c) (fun _ => c) 1 hsEta hsEta he he
  have hg2 := exists_uniform_product_bound (fun beta : J => (interfaceOrbit (beta : P)).2)
    (fun beta : J => (interfaceOrbit (beta : P)).2) (fun _ => c) (fun _ => c) 1 hsGamma hsGamma hg hg
  have he2c := exists_uniform_bound_of_rate_le _ (fun _ : J => c + c) (fun _ => c) 1
    (by norm_num) (fun _ => by linarith only [hc]) he2
  have hg2c := exists_uniform_bound_of_rate_le _ (fun _ : J => c + c) (fun _ => c) 1
    (by norm_num) (fun _ => by linarith only [hc]) hg2
  have he4 := exists_uniform_const_mul_bound _ (fun _ : J => (-4 : ℝ)) (fun _ => c) 1 4
    (by norm_num) (fun _ => by norm_num) he
  have he22 := exists_uniform_const_mul_bound _ (fun _ : J => (2 : ℝ)) (fun _ => c) 1 2
    (by norm_num) (fun _ => by norm_num) he2c
  have hqg := exists_uniform_sum_bound _ _ (fun _ : J => c) 1
    (fun beta => contDiff_const.mul (hsEta beta))
    (fun beta => contDiff_const.mul ((hsEta beta).mul (hsEta beta))) he4 he22
  have he3b := exists_uniform_const_mul_bound _ (fun beta : J => -3 * (beta : ℝ)) (fun _ => c) 1 12
    (by norm_num) (fun beta => by
      rw [abs_mul, abs_of_nonpos (by norm_num : (-3 : ℝ) ≤ 0), abs_of_pos (beta : P).property.1]
      linarith only [(beta : P).property.2]) he
  have he2b := exists_uniform_const_mul_bound _ (fun beta : J => (beta : ℝ)) (fun _ => c) 1 4
    (by norm_num) (fun beta => by rw [abs_of_pos (beta : P).property.1];exact (beta : P).property.2.le) he2c
  have hqh1 := exists_uniform_sum_bound _ _ (fun _ : J => c) 1
    (fun beta => (hsGamma beta).mul (hsGamma beta))
    (fun beta => contDiff_const.mul (hsEta beta)) hg2c he3b
  have hqh := exists_uniform_sum_bound _ _ (fun _ : J => c) 1
    (fun beta => ((hsGamma beta).mul (hsGamma beta)).add (contDiff_const.mul (hsEta beta)))
    (fun beta => contDiff_const.mul ((hsEta beta).mul (hsEta beta))) hqh1 he2b
  refine ⟨c, hc, hpair, ?_⟩
  intro k
  obtain ⟨A, hA, ha⟩ := hqg k
  obtain ⟨B, hB, hb⟩ := hqh k
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro beta y hy
  have h1 := ha beta y hy
  have h2 := hb beta y hy
  have eqG : (fun t => -4 * eta (beta : P) t + 2 * (eta (beta : P) t * eta (beta : P) t)) = qGauge (beta : P) := by
    funext t;dsimp only [qGauge];ring
  have eqH : (fun t => ((interfaceOrbit (beta : P)).2 t * (interfaceOrbit (beta : P)).2 t +
      (-3 * (beta : ℝ)) * eta (beta : P) t) + (beta : ℝ) * (eta (beta : P) t * eta (beta : P) t)) = qDefect (beta : P) := by
    funext t;dsimp only [qDefect];ring
  rw [eqG] at h1
  rw [eqH] at h2
  simpa only [add_mul] using add_le_add h1 h2

end GiantVortex.RightTailCanonicalJets

end
