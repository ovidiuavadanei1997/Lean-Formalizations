module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy identities for classical CHMO solutions

The first integral is equation (2c.7) on journal page 122 of the original
CHMO article. The scalar energy is the expression differentiated in the proof
of Lemma 2.2. These identities use only local classical regularity and the
actual CHMO differential equations. No endpoint condition, sign estimate,
existence theorem, or prescribed energy value is assumed.
-/

public section

namespace GiantVortex.CHMOEnergy

/-- The literal first-integral expression in CHMO equation (2c.7). -/
@[expose] noncomputable def energy (κ : ℝ) (Ψ A : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv Ψ x) ^ 2 + κ ^ 2 *
    ((deriv A x) ^ 2 - Ψ x ^ 4 / 2 + Ψ x ^ 2 - Ψ x ^ 2 * A x ^ 2)

/-- The scalar energy used in the monotonicity argument of CHMO Lemma 2.2. -/
@[expose] noncomputable def scalarEnergy (κ : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv Ψ x) ^ 2 / 2 - κ ^ 2 * (Ψ x ^ 4 / 4 - Ψ x ^ 2 / 2)

/-- At any classical solution point, the derivative of the CHMO first
integral is zero. This is a local ODE calculation, independent of boundary data. -/
theorem hasDerivAt_energy_zero {κ x : ℝ} {Ψ A : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hA : ContDiffAt ℝ 2 A x)
    (hΨode : deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hAode : deriv (deriv A) x = Ψ x ^ 2 * A x) :
    HasDerivAt (energy κ Ψ A) 0 x := by
  have hΨ₀ := (hΨ.differentiableAt (by norm_num)).hasDerivAt
  have hA₀ := (hA.differentiableAt (by norm_num)).hasDerivAt
  have hΨ₁ := ((hΨ.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hA₁ := ((hA.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hD := (hΨ₁.pow 2).add
    (((((hA₁.pow 2).sub ((hΨ₀.pow 4).div_const 2)).add (hΨ₀.pow 2)).sub
      ((hΨ₀.pow 2).mul (hA₀.pow 2))).const_mul (κ ^ 2))
  convert hD using 1
  · rfl
  · rw [hΨode, hAode]
    simp only [Pi.pow_apply]
    ring

/-- The derivative form of the local first-integral calculation. -/
theorem deriv_energy_zero {κ x : ℝ} {Ψ A : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hA : ContDiffAt ℝ 2 A x)
    (hΨode : deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hAode : deriv (deriv A) x = Ψ x ^ 2 * A x) :
    deriv (energy κ Ψ A) x = 0 :=
  (hasDerivAt_energy_zero hΨ hA hΨode hAode).deriv

/-- Every classical CHMO solution on a convex open real domain has constant
first-integral value throughout that domain. The value itself is not specified. -/
theorem energy_const {κ : ℝ} {Ψ A : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hconv : Convex ℝ s)
    (hΨ : ContDiffOn ℝ 2 Ψ s) (hA : ContDiffOn ℝ 2 A s)
    (hΨode : ∀ x ∈ s, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hAode : ∀ x ∈ s, deriv (deriv A) x = Ψ x ^ 2 * A x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    energy κ Ψ A x = energy κ Ψ A y := by
  have hD : ∀ z ∈ s, HasDerivAt (energy κ Ψ A) 0 z := by
    intro z hz
    exact hasDerivAt_energy_zero (hΨ.contDiffAt (hs.mem_nhds hz))
      (hA.contDiffAt (hs.mem_nhds hz)) (hΨode z hz) (hAode z hz)
  exact hs.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) hx hy

/-- The scalar-energy derivative at a classical point. Only the scalar ODE
is needed: the gauge profile occurs by value, not by its derivatives. -/
theorem hasDerivAt_scalarEnergy {κ x : ℝ} {Ψ A : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hΨode : deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2)) :
    HasDerivAt (scalarEnergy κ Ψ) (κ ^ 2 * A x ^ 2 * Ψ x * deriv Ψ x) x := by
  have hΨ₀ := (hΨ.differentiableAt (by norm_num)).hasDerivAt
  have hΨ₁ := ((hΨ.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hD := ((hΨ₁.pow 2).div_const 2).sub
    ((((hΨ₀.pow 4).div_const 4).sub ((hΨ₀.pow 2).div_const 2)).const_mul (κ ^ 2))
  convert hD using 1
  · rfl
  · rw [hΨode]
    ring

/-- The derivative form of the local scalar-energy identity. -/
theorem deriv_scalarEnergy {κ x : ℝ} {Ψ A : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hΨode : deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2)) :
    deriv (scalarEnergy κ Ψ) x = κ ^ 2 * A x ^ 2 * Ψ x * deriv Ψ x :=
  (hasDerivAt_scalarEnergy hΨ hΨode).deriv

end GiantVortex.CHMOEnergy

end
