module

public import GiantVortex.PrivateScalarRayLimits
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary same-equation Wronskian and positive-ray classification.
All conclusions are restricted to the stated closed ray. Unelaborated text. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateScalarWronskian

open PrivateScalarRayLimits

/-- Literal W(u,v)=u v'-u' v, with the supplied velocities explicit. -/
@[expose] noncomputable def wronskian
    (u up v vp : ℝ → ℝ) (x : ℝ) : ℝ := u x * vp x - up x * v x

theorem wronskian_hasDerivWithinAt_zero {c : ℝ}
    (p u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    {x : ℝ} (hx : x ≤ c) :
    HasDerivWithinAt (wronskian u up v vp) 0 (Iic c) x := by
  have h : HasDerivWithinAt
      (fun t : ℝ => u t * vp t - up t * v t)
      (up x * vp x + u x * (p x * v x) -
        (p x * u x * v x + up x * vp x)) (Iic c) x :=
    ((hu x hx).fun_mul (hvp x hx)).fun_sub
      ((hup x hx).fun_mul (hv x hx))
  have heq : up x * vp x + u x * (p x * v x) -
      (p x * u x * v x + up x * vp x) = 0 := by ring
  exact (h.congr_deriv heq).congr (fun _ _ => rfl) rfl

theorem wronskian_eq_on_Iic {c : ℝ}
    (p u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    {x y : ℝ} (hx : x ≤ c) (hy : y ≤ c) :
    wronskian u up v vp x = wronskian u up v vp y :=
  eq_of_hasDerivWithinAt_zero_Iic (wronskian u up v vp)
    (fun _ hz => wronskian_hasDerivWithinAt_zero p u up v vp hu hup hv hvp hz) hx hy

theorem quotient_hasDerivWithinAt {c : ℝ}
    (u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    {x : ℝ} (hx : x ≤ c) (hnz : v x ≠ 0) :
    HasDerivWithinAt (fun t => u t / v t)
      (-wronskian u up v vp x / (v x) ^ 2) (Iic c) x := by
  convert (hu x hx).fun_div (hv x hx) hnz using 1
  dsimp only [wronskian]
  ring

theorem scale_eq_on_positive_ray_of_finite_ratio {c A : ℝ}
    (p u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < v x)
    (hvzero : Tendsto v atBot (𝓝 0))
    (hratio : Tendsto (fun x => u x / v x) atBot (𝓝 A)) :
    ∀ x ∈ Iic c, u x = A * v x ∧ up x = A * vp x := by
  have hW : ∀ x ∈ Iic c,
      wronskian u up v vp x = wronskian u up v vp c :=
    fun x hx => wronskian_eq_on_Iic p u up v vp hu hup hv hvp hx le_rfl
  have hq : ∀ x ∈ Iic c,
      HasDerivWithinAt (fun t => u t / v t)
        (-wronskian u up v vp c / (v x) ^ 2) (Iic c) x := by
    intro x hx
    have hd := quotient_hasDerivWithinAt u up v vp hu hv hx (ne_of_gt (hpos x hx))
    rw [hW x hx] at hd
    exact hd
  have hcoef := coefficient_eq_zero_of_finite_limit
    (fun t => u t / v t) v hq hpos hvzero hratio
  have hWzero : wronskian u up v vp c = 0 := neg_eq_zero.mp hcoef
  have hqzero : ∀ x ∈ Iic c,
      HasDerivWithinAt (fun t => u t / v t) 0 (Iic c) x := by
    intro x hx
    simpa only [hWzero, neg_zero, zero_div] using hq x hx
  have hqeq : ∀ x ∈ Iic c, u x / v x = u c / v c :=
    fun x hx => eq_of_hasDerivWithinAt_zero_Iic
      (fun t => u t / v t) hqzero hx le_rfl
  have hconst : Tendsto (fun x => u x / v x) atBot (𝓝 (u c / v c)) := by
    apply (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => u c / v c) atBot (𝓝 (u c / v c))).congr'
    filter_upwards [eventually_le_atBot c] with x hx
    exact (hqeq x hx).symm
  have hcA : u c / v c = A := tendsto_nhds_unique hconst hratio
  intro x hx
  have hux : u x = A * v x :=
    (div_eq_iff (ne_of_gt (hpos x hx))).mp ((hqeq x hx).trans hcA)
  have hWx : u x * vp x - up x * v x = 0 :=
    (hW x hx).trans hWzero
  have hprod : (up x - A * vp x) * v x = 0 := by
    calc
      (up x - A * vp x) * v x = -(u x * vp x - up x * v x) := by
        rw [hux]
        ring
      _ = 0 := by rw [hWx, neg_zero]
  exact ⟨hux, sub_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (hpos x hx)))⟩

end GiantVortex.PrivateScalarWronskian

end
