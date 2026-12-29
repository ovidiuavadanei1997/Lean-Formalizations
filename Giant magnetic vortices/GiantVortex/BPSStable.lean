module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
import GiantVortex.BPSOrbit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace GiantVortex.BPS

private theorem stable_multiple {P G p q x z : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (G t * P t) t)
    (hPpos : ∀ t, 0 < P t) (hppos : ∀ t, 0 < p t)
    (hp : ∀ t, HasDerivAt p (G t * p t + P t * q t) t)
    (hq : ∀ t, HasDerivAt q (2 * P t * p t) t)
    (hx : ∀ t, HasDerivAt x (G t * x t + P t * z t) t)
    (hz : ∀ t, HasDerivAt z (2 * P t * x t) t)
    (hPr : Tendsto P atTop (𝓝 1))
    (hpr : Tendsto p atTop (𝓝 0)) (hqr : Tendsto q atTop (𝓝 0))
    (hxr : Tendsto x atTop (𝓝 0)) (hzr : Tendsto z atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ t, x t = c * p t ∧ z t = c * q t := by
  let W (t : ℝ) := (x t * q t - z t * p t) / P t
  have hd (t) : HasDerivAt W 0 t := by
    have hu := ((hx t).fun_mul (hq t)).fun_sub ((hz t).fun_mul (hp t))
    convert hu.fun_div (hP t) (hPpos t).ne' using 1
    ring
  have hw : Tendsto W atTop (𝓝 0) := by
    simpa only [W, Pi.div_def, zero_mul, sub_self, zero_div] using
      ((hxr.mul hqr).sub (hzr.mul hpr)).div hPr one_ne_zero
  have he (t) : x t * q t = z t * p t := by
    have hc (s) : W t = W s :=
      is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
        (fun y => (hd y).deriv) t s
    have hw0 : W t = 0 := tendsto_nhds_unique
      (show Tendsto W atTop (𝓝 (W t)) from tendsto_const_nhds.congr (fun s => hc s)) hw
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hw0).resolve_right (hPpos t).ne')
  have hr (t) : HasDerivAt (fun s => x s / p s) 0 t := by
    have hn : (G t * x t + P t * z t) * p t - x t * (G t * p t + P t * q t) = 0 := by
      calc
        _ = P t * (z t * p t - x t * q t) := by ring
        _ = 0 := by rw [he t, sub_self, mul_zero]
    simpa only [hn, zero_div] using (hx t).fun_div (hp t) (hppos t).ne'
  let c := x 0 / p 0
  refine ⟨c, fun t => ?_⟩
  have hc : x t / p t = c :=
    is_const_of_deriv_eq_zero (fun y => (hr y).differentiableAt)
      (fun y => (hr y).deriv) t 0
  have hxt := (div_eq_iff (hppos t).ne').mp hc
  refine ⟨hxt, mul_right_cancel₀ (hppos t).ne' ?_⟩
  rw [← he t, hxt]
  ring

private theorem translation_derivatives {P G : ℝ → ℝ}
    (hP : Differentiable ℝ P) (hG : Differentiable ℝ G)
    (ep : deriv P = fun t => G t * P t) (eq : deriv G = fun t => P t ^ 2 - 1) :
    (∀ t, HasDerivAt (deriv P) (G t * deriv P t + P t * deriv G t) t) ∧
    (∀ t, HasDerivAt (deriv G) (2 * P t * deriv P t) t) := by
  constructor
  · intro t
    have h := (hG t).hasDerivAt.fun_mul (hP t).hasDerivAt
    rw [← ep] at h
    convert h using 1
    ring
  · intro t
    have h := ((hP t).hasDerivAt.fun_pow 2).sub_const 1
    rw [← eq] at h
    convert h using 1
    ring

/-- The first order equations force any right-decaying Jacobi field
to be a translation, which the left normalization excludes. -/
theorem zero_of_linearized (β : Set.Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ)) (hV : InterfaceJacobiSolution β V)
    (hs : ∀ t, deriv V.1 t = (interfaceOrbit β).2 t * V.1 t + (interfaceOrbit β).1 t * V.2 t ∧
      deriv V.2 t = 2 * (interfaceOrbit β).1 t * V.1 t)
    (hn : Tendsto V.2 atBot (𝓝 0))
    (hr : Tendsto V.1 atTop (𝓝 0) ∧ Tendsto V.2 atTop (𝓝 0)) : V = (0, 0) := by
  let P := (interfaceOrbit β).1
  let G := (interfaceOrbit β).2
  have sol : InterfaceSolution β (P, G) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  obtain ⟨cP, cG, _, _, hPl, _, hPr, hGr⟩ := sol
  have dP : Differentiable ℝ P := cP.differentiable (by decide)
  have dG : Differentiable ℝ G := cG.differentiable (by decide)
  have ep : deriv P = fun t => G t * P t := funext fun t => (first_order β hβ t).1
  have eq : deriv G = fun t => P t ^ 2 - 1 := funext fun t => (first_order β hβ t).2
  obtain ⟨hp, hq⟩ := translation_derivatives dP dG ep eq
  have hP (t) : HasDerivAt P (G t * P t) t := congrFun ep t ▸ (dP t).hasDerivAt
  have hx (t) : HasDerivAt V.1 (G t * V.1 t + P t * V.2 t) t :=
    (hs t).1 ▸ (hV.1.differentiable (by decide) t).hasDerivAt
  have hz (t) : HasDerivAt V.2 (2 * P t * V.1 t) t :=
    (hs t).2 ▸ (hV.2.1.differentiable (by decide) t).hasDerivAt
  have hpr : Tendsto (deriv P) atTop (𝓝 0) := by
    rw [ep]
    simpa only [zero_mul] using hGr.mul hPr
  have hqr : Tendsto (deriv G) atTop (𝓝 0) := by
    rw [eq]
    simpa only [one_pow, sub_self] using (hPr.pow 2).sub_const 1
  have hql : Tendsto (deriv G) atBot (𝓝 (-1)) := by
    rw [eq]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] using (hPl.pow 2).sub_const 1
  have signs := (interfaceOrbit_characterization β).2.1
  obtain ⟨c, hc⟩ := stable_multiple hP (fun t => (signs t).1) (fun t => (signs t).2.2.1)
    hp hq hx hz hPr hpr hqr hr.1 hr.2
  have hlim : Tendsto V.2 atBot (𝓝 (c * -1)) :=
    (hql.const_mul c).congr (fun t => (hc t).2.symm)
  have hzero : c = 0 := by simpa only [mul_neg_one, neg_eq_zero] using tendsto_nhds_unique hlim hn
  subst c
  exact Prod.ext (funext fun t => (hc t).1.trans (zero_mul _))
    (funext fun t => (hc t).2.trans (zero_mul _))

end GiantVortex.BPS

end
