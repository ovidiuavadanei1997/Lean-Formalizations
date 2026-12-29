module

public import GiantVortex.RadialStaticGreen
import GiantVortex.ScalarDriftMaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the scalar deficit with the order-zero Green solution.
Only the prescribed source and the minimum of the potential enter. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialStatic

private theorem interior_second {f g : ℝ → ℝ} {a x z : ℝ} (hx : a < x)
    (hd : ∀ t ∈ Ioi a, HasDerivAt f (g t) t) (he : HasDerivAt g z x) :
    deriv (deriv f) x = z := by
  have hh : deriv f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (hd t ht).deriv
  exact (he.congr_of_eventuallyEq hh).deriv

/-- Scalar comparison in the original radius. The rate gap makes the
Dirichlet Green integral converge even against the growing mode. -/
theorem deficit_bound {q R A : ℝ} {φ F : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hR : 1 ≤ R) (hqR : 1 ≤ q * R)
    (hA : 0 ≤ A) (hF : ContinuousOn F (Ici R))
    (hsrc : ∀ u ∈ Ici R, |F u| ≤ A * Real.exp (-(q + q) * u))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hlim : Tendsto φ atTop (𝓝 1))
    (hop : ∀ u ∈ Ici R, -F u ≤ -deriv (deriv φ) u + u⁻¹ * (-deriv φ u) - q^2 * (1 - φ u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ici R, 1 - φ u ≤ C * Real.exp (-q * u) := by
  have hR0 := zero_lt_one.trans_le hR
  have hpos (x : ℝ) (hx : 0 ≤ x) := add_pos_of_pos_of_nonneg hR0 hx
  have hsub : MapsTo (fun x => R + x) (Ici (0 : ℝ)) (Ici R) :=
    fun _ hx => le_add_of_nonneg_right hx
  have hsrc' (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      |F (R + x)| ≤ A * Real.exp (-(q + q) * x) :=
    (hsrc _ (hsub hx)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hR0.le)
        (neg_nonpos.mpr (add_nonneg hq.le hq.le)))) hA)
  obtain ⟨v, w, B, hB, hv0, hv⟩ := scalar_green_solution (F := fun x => F (R + x))
    hq hq1 hR hqR hA (hF.comp (continuous_const.add continuous_id).continuousOn hsub)
    hsrc' (1 - φ R)
  have he : Tendsto (fun x : ℝ => B * Real.exp (-q * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))).const_mul B
  have hvlim : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using (hv x hx).1
  let d := fun x => 1 - φ (R + x) - v x
  let d' := fun x => -deriv φ (R + x) - w x
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt d (d' x) x := by
    intro x hx
    have hh := ((hφ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hpos x hx.le))).hasDerivAt.comp x ((hasDerivAt_id x).const_add R)
    simpa only [Function.comp_def, id_eq, mul_one, Pi.sub_def, Pi.neg_def, d, d'] using
      (hh.const_sub 1).sub ((hv x hx.le).2.1.hasDerivAt (Ici_mem_nhds hx))
  have hdc : ContinuousOn d (Ici 0) := by
    have hc : ContinuousOn v (Ici 0) := fun x hx => (hv x hx).2.1.continuousWithinAt
    exact (continuousOn_const.sub (hφ.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn (fun x hx => hpos x hx))).sub hc
  have hdl : Tendsto d atTop (𝓝 0) := by
    have hshift : Tendsto (fun x : ℝ => R + x) atTop atTop :=
      tendsto_atTop_add_const_left atTop R tendsto_id
    simpa only [Function.comp_def, sub_self, d] using
      ((hlim.comp hshift).const_sub 1).sub hvlim
  have comp : ∀ x ∈ Ici (0 : ℝ), d x ≤ 0 := by
    refine scalar_drift_maximum_principle_atTop (p := fun x => (R + x)⁻¹)
      (V := fun _ => q^2) hdc (by simp only [d, add_zero, hv0, sub_self, le_refl])
      hdl (fun _ _ => sq_pos_of_pos hq) ?_
    intro x hx
    have h₂ := ((hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one
      |>.differentiableAt (isOpen_Ioi.mem_nhds (hpos x hx.le))).hasDerivAt.comp x
        ((hasDerivAt_id x).const_add R)
    have h₂' : HasDerivAt d'
        (-deriv (deriv φ) (R + x) -
          (-1 / (R + x) * w x + q^2 * v x - F (R + x))) x := by
      simpa only [Function.comp_def, id_eq, mul_one, Pi.sub_def, Pi.neg_def, d'] using
        h₂.neg.sub ((hv x hx.le).2.2.hasDerivAt (Ici_mem_nhds hx))
    rw [interior_second hx hd h₂', (hd x hx).deriv]
    dsimp only [d, d']
    rw [neg_div, one_div]
    linarith only [hop _ (hsub hx.le)]
  refine ⟨B * Real.exp (q * R), by positivity, ?_⟩
  intro u hu
  have hx := sub_nonneg.mpr (show R ≤ u from hu)
  have hh := comp (u - R) hx
  dsimp only [d] at hh
  rw [show R + (u - R) = u by ring] at hh
  refine (sub_nonpos.mp hh).trans ((le_abs_self _).trans ((hv _ hx).1.trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add, show -q * (u - R) = q * R + -q * u by ring]

end GiantVortex.RadialStatic
end
