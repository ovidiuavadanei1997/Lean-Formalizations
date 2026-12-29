module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Cauchy uniqueness for the CHMO equations

The state is `(Ψ, Ψ', A, A')`. These ordinary IVP helpers prove uniqueness
for two given global solutions with matching Cauchy data. They establish
neither a global solution nor the transition-layer boundary-value theorem.
The polynomial field is only locally Lipschitz; no global Lipschitz bound
is assumed. The proof uses Mathlib's uniqueness theorem for global integral
curves of a C¹ vector field on a vector space.
-/

public section

open scoped Manifold

namespace GiantVortex.CHMOIVP

/-- The exact first-order form of CHMO equations (1.1)-(1.2), printed p. 117. -/
@[expose] def vectorField (κ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 1, κ ^ 2 * z 0 * (z 0 ^ 2 - 1 + z 2 ^ 2), z 3, z 0 ^ 2 * z 2]

/-- The CHMO polynomial state field is C¹ on its entire state space. -/
theorem contDiff_vectorField (κ : ℝ) : ContDiff ℝ 1 (vectorField κ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun z : Fin 4 → ℝ => z 1)
    fun_prop
  · change ContDiff ℝ 1
      (fun z : Fin 4 → ℝ => κ ^ 2 * z 0 * (z 0 ^ 2 - 1 + z 2 ^ 2))
    fun_prop
  · change ContDiff ℝ 1 (fun z : Fin 4 → ℝ => z 3)
    fun_prop
  · change ContDiff ℝ 1 (fun z : Fin 4 → ℝ => z 0 ^ 2 * z 2)
    fun_prop

set_option backward.isDefEq.respectTransparency false in
/-- Two given global state solutions of the CHMO field agree globally if
their values agree at one time. This is an IVP uniqueness theorem only. -/
theorem state_curve_unique (κ : ℝ) (f g : ℝ → (Fin 4 → ℝ)) (t₀ : ℝ)
    (hf : ∀ t : ℝ, HasDerivAt f (vectorField κ (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (vectorField κ (g t)) t)
    (heq : f t₀ = g t₀) : f = g := by
  apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (I := 𝓘(ℝ, Fin 4 → ℝ)) (v := vectorField κ) (t₀ := t₀)
  · exact contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_vectorField κ)
  · intro t
    apply HasFDerivAt.hasMFDerivAt
    erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hf t).hasFDerivAt
  · intro t
    apply HasFDerivAt.hasMFDerivAt
    erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hg t).hasFDerivAt
  · exact heq

/-- The four-dimensional Cauchy state of two classical profiles. -/
@[expose] noncomputable def state (Ψ A : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![Ψ t, deriv Ψ t, A t, deriv A t]

/-- A C² pair satisfying the two second-order equations gives an actual
first-order state trajectory. -/
theorem state_hasDerivAt (κ : ℝ) (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ t : ℝ,
      deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2) ∧
      deriv (deriv A) t = Ψ t ^ 2 * A t) (t : ℝ) :
    HasDerivAt (state Ψ A) (vectorField κ (state Ψ A t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt Ψ (deriv Ψ t) t
    exact ((hΨ.differentiable (by decide)) t).hasDerivAt
  · change HasDerivAt (deriv Ψ) (κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2)) t
    rw [← (hode t).1]
    exact (hΨ.differentiable_deriv_two t).hasDerivAt
  · change HasDerivAt A (deriv A t) t
    exact ((hA.differentiable (by decide)) t).hasDerivAt
  · change HasDerivAt (deriv A) (Ψ t ^ 2 * A t) t
    rw [← (hode t).2]
    exact (hA.differentiable_deriv_two t).hasDerivAt

/-- Given two global classical CHMO pairs, equality of the four Cauchy data
at one point forces equality of both entire profiles. No boundary conditions
or existence assertion are included in this ordinary helper. -/
theorem profiles_unique_of_same_cauchy_data
    (κ : ℝ) (Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ) (t₀ : ℝ)
    (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hA₁ : ContDiff ℝ 2 A₁)
    (hΨ₂ : ContDiff ℝ 2 Ψ₂) (hA₂ : ContDiff ℝ 2 A₂)
    (hode₁ : ∀ t : ℝ,
      deriv (deriv Ψ₁) t = κ ^ 2 * Ψ₁ t * (Ψ₁ t ^ 2 - 1 + A₁ t ^ 2) ∧
      deriv (deriv A₁) t = Ψ₁ t ^ 2 * A₁ t)
    (hode₂ : ∀ t : ℝ,
      deriv (deriv Ψ₂) t = κ ^ 2 * Ψ₂ t * (Ψ₂ t ^ 2 - 1 + A₂ t ^ 2) ∧
      deriv (deriv A₂) t = Ψ₂ t ^ 2 * A₂ t)
    (hΨ₀ : Ψ₁ t₀ = Ψ₂ t₀) (hdΨ₀ : deriv Ψ₁ t₀ = deriv Ψ₂ t₀)
    (hA₀ : A₁ t₀ = A₂ t₀) (hdA₀ : deriv A₁ t₀ = deriv A₂ t₀) :
    Ψ₁ = Ψ₂ ∧ A₁ = A₂ := by
  have hstate : state Ψ₁ A₁ t₀ = state Ψ₂ A₂ t₀ := by
    ext i
    fin_cases i
    · exact hΨ₀
    · exact hdΨ₀
    · exact hA₀
    · exact hdA₀
  have hcurves := state_curve_unique κ (state Ψ₁ A₁) (state Ψ₂ A₂) t₀
    (state_hasDerivAt κ Ψ₁ A₁ hΨ₁ hA₁ hode₁)
    (state_hasDerivAt κ Ψ₂ A₂ hΨ₂ hA₂ hode₂) hstate
  constructor
  · funext t
    exact congrArg (fun f : ℝ → (Fin 4 → ℝ) => f t 0) hcurves
  · funext t
    exact congrArg (fun f : ℝ → (Fin 4 → ℝ) => f t 2) hcurves

set_option backward.isDefEq.respectTransparency false in
/-- State trajectories satisfying the CHMO equation only on an open finite
interval agree throughout that interval when their Cauchy states agree at
one interior time. No differential equation outside the interval is assumed. -/
theorem state_curve_unique_on_Ioo
    (κ a b t₀ : ℝ) (f g : ℝ → (Fin 4 → ℝ))
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f (vectorField κ (f t)) t)
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g (vectorField κ (g t)) t)
    (heq : f t₀ = g t₀) : Set.EqOn f g (Set.Ioo a b) := by
  apply isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I := 𝓘(ℝ, Fin 4 → ℝ)) (v := vectorField κ) (t₀ := t₀) ht₀
  · exact contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_vectorField κ)
  · intro t ht
    apply HasFDerivWithinAt.hasMFDerivWithinAt
    erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hf t ht).hasFDerivAt.hasFDerivWithinAt
  · intro t ht
    apply HasFDerivWithinAt.hasMFDerivWithinAt
    erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hg t ht).hasFDerivAt.hasFDerivWithinAt
  · exact heq

/-- A double zero of the scalar component of a given global classical CHMO
pair forces that component to vanish identically. This is the IVP exclusion
used in CHMO Lemma 2.2, without any transition-layer existence assertion. -/
theorem scalar_eq_zero_of_double_zero
    (κ : ℝ) (Ψ A : ℝ → ℝ) (t₀ : ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ t : ℝ,
      deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2) ∧
      deriv (deriv A) t = Ψ t ^ 2 * A t)
    (hΨ₀ : Ψ t₀ = 0) (hdΨ₀ : deriv Ψ t₀ = 0) : Ψ = 0 := by
  let g : ℝ → (Fin 4 → ℝ) := fun t =>
    ![0, 0, A t₀ + deriv A t₀ * (t - t₀), deriv A t₀]
  have hg : ∀ t : ℝ, HasDerivAt g (vectorField κ (g t)) t := by
    intro t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
      exact hasDerivAt_const t 0
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (κ ^ 2 * 0 * (0 ^ 2 - 1 + (A t₀ + deriv A t₀ * (t - t₀)) ^ 2)) t
      simpa only [mul_zero, zero_mul] using (hasDerivAt_const t (0 : ℝ))
    · change HasDerivAt (fun s : ℝ => A t₀ + deriv A t₀ * (s - t₀)) (deriv A t₀) t
      simpa only [mul_one] using
        (((hasDerivAt_id' t).sub_const t₀).const_mul (deriv A t₀)).const_add (A t₀)
    · change HasDerivAt (fun _ : ℝ => deriv A t₀)
        ((0 : ℝ) ^ 2 * (A t₀ + deriv A t₀ * (t - t₀))) t
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
        (hasDerivAt_const t (deriv A t₀))
  have hmatch : state Ψ A t₀ = g t₀ := by
    ext i
    fin_cases i <;> simp [state, g, hΨ₀, hdΨ₀]
  have heq := state_curve_unique κ (state Ψ A) g t₀
    (state_hasDerivAt κ Ψ A hΨ hA hode) hg hmatch
  funext t
  exact congrArg (fun f : ℝ → (Fin 4 → ℝ) => f t 0) heq

end GiantVortex.CHMOIVP

end
