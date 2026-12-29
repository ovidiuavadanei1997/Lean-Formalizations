module

public import GiantVortex.PrivateScalarWronskian
public import GiantVortex.PrivateScalarFiniteContinuation
import Mathlib.Tactic.Ring

/-! Ordinary unrestricted common-equation classification from a finite
quotient limit. Positivity is needed only eventually; actual finite-interval
uniqueness continues equality through any later zeros. Unelaborated text. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateScalarRecessiveClassification

open PrivateScalarWronskian PrivateScalarFiniteContinuation

theorem ratio_limit_transfer {A : ℝ} (u v D : ℝ → ℝ)
    (hD : ∀ᶠ x : ℝ in atBot, D x ≠ 0)
    (hu : Tendsto (fun x => u x / D x) atBot (𝓝 A))
    (hv : Tendsto (fun x => v x / D x) atBot (𝓝 (1 : ℝ))) :
    Tendsto (fun x => u x / v x) atBot (𝓝 A) := by
  have h := hu.div hv (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun x => (u x / D x) / (v x / D x)) =ᶠ[atBot]
      (fun x => u x / v x) := by
    filter_upwards [hD] with x hx
    exact div_div_div_cancel_right₀ hx (u x) (v x)
  simpa only [div_one] using h.congr' heq

theorem eventually_pos_of_ratio_one (v D : ℝ → ℝ)
    (hD : ∀ᶠ x : ℝ in atBot, 0 < D x)
    (hv : Tendsto (fun x => v x / D x) atBot (𝓝 (1 : ℝ))) :
    ∀ᶠ x : ℝ in atBot, 0 < v x := by
  have hr : ∀ᶠ x : ℝ in atBot, 0 < v x / D x :=
    hv.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hD, hr] with x hx hratio
  have hmul := mul_pos hratio hx
  simpa only [div_mul_cancel₀ (v x) (ne_of_gt hx)] using hmul

theorem tendsto_zero_of_ratio_limit {B : ℝ} (v D : ℝ → ℝ)
    (hD : ∀ᶠ x : ℝ in atBot, D x ≠ 0)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hv : Tendsto (fun x => v x / D x) atBot (𝓝 B)) :
    Tendsto v atBot (𝓝 0) := by
  have h : Tendsto (fun x => (v x / D x) * D x) atBot (𝓝 0) := by
    simpa only [mul_zero] using hv.mul hDzero
  apply h.congr'
  filter_upwards [hD] with x hx
  exact div_mul_cancel₀ (v x) hx

theorem scale_eq_on_ray_of_eventually_pos {c A : ℝ}
    (p u up v vp : ℝ → ℝ) (hp : ContinuousOn p (Iic c))
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hpos : ∀ᶠ x : ℝ in atBot, 0 < v x)
    (hvzero : Tendsto v atBot (𝓝 0))
    (hratio : Tendsto (fun x => u x / v x) atBot (𝓝 A)) :
    ∀ x ∈ Iic c, u x = A * v x ∧ up x = A * vp x := by
  obtain ⟨d₀, hd₀⟩ := eventually_atBot.mp hpos
  let d := min c d₀
  have hdc : d ≤ c := min_le_left c d₀
  have hsub : Iic d ⊆ Iic c := fun _ hx => hx.trans hdc
  have htail : ∀ x ∈ Iic d, u x = A * v x ∧ up x = A * vp x :=
    scale_eq_on_positive_ray_of_finite_ratio p u up v vp
      (fun x hx => (hu x (hsub hx)).mono hsub)
      (fun x hx => (hup x (hsub hx)).mono hsub)
      (fun x hx => (hv x (hsub hx)).mono hsub)
      (fun x hx => (hvp x (hsub hx)).mono hsub)
      (fun x hx => hd₀ x (hx.trans (min_le_right c d₀))) hvzero hratio
  intro x hx
  by_cases hxd : x ≤ d
  · exact htail x hxd
  · have hdx : d ≤ x := (lt_of_not_ge hxd).le
    have hinterval : Icc d x ⊆ Iic c := fun _ ht => ht.2.trans hx
    exact scale_unique_on_Icc p u up v vp (hp.mono hinterval)
      (fun t ht => (hu t (hinterval ht)).mono hinterval)
      (fun t ht => (hup t (hinterval ht)).mono hinterval)
      (fun t ht => (hv t (hinterval ht)).mono hinterval)
      (fun t ht => (hvp t (hinterval ht)).mono hinterval)
      (htail d le_rfl).1 (htail d le_rfl).2 x ⟨hdx, le_rfl⟩

theorem normalized_common_ode_unique {c : ℝ}
    (p u up v vp : ℝ → ℝ) (hp : ContinuousOn p (Iic c))
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hpos : ∀ᶠ x : ℝ in atBot, 0 < v x)
    (hvzero : Tendsto v atBot (𝓝 0))
    (hratio : Tendsto (fun x => u x / v x) atBot (𝓝 (1 : ℝ))) :
    ∀ x ∈ Iic c, u x = v x ∧ up x = vp x := by
  simpa only [one_mul] using
    scale_eq_on_ray_of_eventually_pos p u up v vp hp hu hup hv hvp hpos hvzero hratio

theorem existsUnique_scale_of_finite_ratio {c : ℝ}
    (p u up v vp : ℝ → ℝ) (hp : ContinuousOn p (Iic c))
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hpos : ∀ᶠ x : ℝ in atBot, 0 < v x)
    (hvzero : Tendsto v atBot (𝓝 0))
    (hratio : ∃ A : ℝ, Tendsto (fun x => u x / v x) atBot (𝓝 A)) :
    ∃! A : ℝ, ∀ x ∈ Iic c, u x = A * v x ∧ up x = A * vp x := by
  obtain ⟨A, hA⟩ := hratio
  have hscale := scale_eq_on_ray_of_eventually_pos p u up v vp
    hp hu hup hv hvp hpos hvzero hA
  refine ⟨A, hscale, ?_⟩
  intro B hB
  obtain ⟨d, hd⟩ := eventually_atBot.mp hpos
  let x := min c d
  have hxc : x ≤ c := min_le_left c d
  have hvx : 0 < v x := hd x (min_le_right c d)
  have hprod : (B - A) * v x = 0 := by
    calc
      (B - A) * v x = B * v x - A * v x := by ring
      _ = 0 := sub_eq_zero.mpr ((hB x hxc).1.symm.trans (hscale x hxc).1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt hvx))

theorem amplitude_ne_zero_of_nonzero_position {c A : ℝ}
    (u v : ℝ → ℝ) (hscale : ∀ x ∈ Iic c, u x = A * v x)
    (hne : ∃ x ∈ Iic c, u x ≠ 0) : A ≠ 0 := by
  intro hA
  obtain ⟨x, hx, hux⟩ := hne
  exact hux (by simpa only [hA, zero_mul] using hscale x hx)

theorem amplitude_ne_zero_of_nonzero_state {c A : ℝ}
    (u up v vp : ℝ → ℝ)
    (hscale : ∀ x ∈ Iic c, u x = A * v x ∧ up x = A * vp x)
    (hne : ∃ x ∈ Iic c, (u x, up x) ≠ (0, 0)) : A ≠ 0 := by
  intro hA
  obtain ⟨x, hx, hstate⟩ := hne
  have hux : u x = 0 := by simpa only [hA, zero_mul] using (hscale x hx).1
  have hupx : up x = 0 := by simpa only [hA, zero_mul] using (hscale x hx).2
  exact hstate (Prod.ext hux hupx)

end GiantVortex.PrivateScalarRecessiveClassification

end
