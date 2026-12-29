module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import GiantVortex.MidpointLeft
import GiantVortex.BoundedSecondDerivativeDecay
import GiantVortex.DerivativeLimitZero
import GiantVortex.InterfaceCompactLimitSigns
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint classification of the midpoint solution. Unlike the
affinely normalized problem, neither end condition is prescribed here. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.Midpoint

private theorem curvature_limit_zero {f : ℝ → ℝ} {a D : ℝ} (hf : ContDiff ℝ 2 f)
    (h : Tendsto f atTop (𝓝 a)) (hd : Tendsto (deriv (deriv f)) atTop (𝓝 D)) :
    D = 0 := by
  have hp := Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_bounded
    f a (|D| + 1) hf h (add_nonneg (abs_nonneg _) zero_le_one)
    ((hd.abs.eventually_lt_const (by linarith : |D| < |D| + 1)).mono fun _ hz => hz.le)
  exact Calculus.deriv_limit_eq_zero_of_tendsto (deriv f) 0 D hf.differentiable_deriv_two hp hd

private theorem right_end {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦeq : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΓeq : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hhalf : Φ 0 = 1 / 2)
    (hΦle : ∀ x, Φ x ≤ 1) (hΦp : ∀ x, 0 ≤ deriv Φ x)
    (hΓpos : ∀ x, 0 ≤ Γ x) (hΓp : ∀ x, deriv Γ x ≤ 0) :
    Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) := by
  let L : ℝ := ⨆ x, Φ x
  let g : ℝ := ⨅ x, Γ x
  have hm := monotone_of_deriv_nonneg (hΦ.differentiable (by norm_num)) hΦp
  have ha := antitone_of_deriv_nonpos (hΓ.differentiable (by norm_num)) hΓp
  have hL : Tendsto Φ atTop (𝓝 L) :=
    tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨x, rfl⟩; exact hΦle x⟩
  have hg : Tendsto Γ atTop (𝓝 g) :=
    tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨x, rfl⟩; exact hΓpos x⟩
  have hLpos : 0 < L := by
    have hu : Φ 0 ≤ L := ge_of_tendsto hL ((eventually_ge_atTop 0).mono fun _ hy => hm hy)
    linarith only [hu, hhalf]
  have hgg : 2 * g * L ^ 2 = 0 := by
    apply curvature_limit_zero hΓ hg
    rw [show deriv (deriv Γ) = _ from funext hΓeq]
    exact (hg.const_mul 2).mul (hL.pow 2)
  have hg0 : g = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hgg).resolve_right (sq_pos_of_pos hLpos).ne')).resolve_left
      (by norm_num)
  have hff : g ^ 2 * L + (β : ℝ) * L * (L ^ 2 - 1) = 0 := by
    apply curvature_limit_zero hΦ hL
    rw [show deriv (deriv Φ) = _ from funext hΦeq]
    exact ((hg.pow 2).mul hL).add ((hL.const_mul _).mul ((hL.pow 2).sub_const 1))
  have hs : (β : ℝ) * L * (L ^ 2 - 1) = 0 := by
    simpa only [hg0, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using hff
  have hsq := (mul_eq_zero.mp hs).resolve_left (mul_pos β.property.1 hLpos).ne'
  have hL1 : L = 1 := by nlinarith only [hLpos, hsq]
  exact ⟨by rwa [← hL1], by rwa [← hg0]⟩

theorem second_shift (f : ℝ → ℝ) (s x : ℝ) :
    deriv (deriv (fun t => f (t + s))) x = deriv (deriv f) (x + s) := by
  rw [show deriv (fun t => f (t + s)) = fun t => deriv f (t + s) from
    funext (deriv_comp_add_const f s)]
  exact deriv_comp_add_const (deriv f) s x

/-- At fixed coupling the value 1/2 selects exactly one translate.
Normalization by the derived intercept allows the use of the full
characterization of the canonical pair. -/
theorem identify {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦeq : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΓeq : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hhalf : Φ 0 = 1 / 2) (hΦrange : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1)
    (hΦp : ∀ x, 0 ≤ deriv Φ x) (hΓpos : ∀ x, 0 ≤ Γ x)
    (hΓp : ∀ x, -Real.sqrt (β : ℝ) ≤ deriv Γ x ∧ deriv Γ x ≤ 0)
    (hH : ∀ x, (deriv Φ x) ^ 2 + (1 / 2 : ℝ) * (deriv Γ x) ^ 2 =
      Γ x ^ 2 * Φ x ^ 2 + ((β : ℝ) / 2) * (1 - Φ x ^ 2) ^ 2)
    (m : ℝ) (hm : (interfaceOrbit β).1 m = 1 / 2) :
    Φ = (fun x => (interfaceOrbit β).1 (x + m)) ∧
      Γ = (fun x => (interfaceOrbit β).2 (x + m)) := by
  obtain ⟨hΦr, hΓr⟩ := right_end hΦ hΓ hΦeq hΓeq hhalf (fun x => (hΦrange x).2)
    hΦp hΓpos (fun x => (hΓp x).2)
  have hs := InterfaceCompactLimitSigns.strict_signs_of_weak_data hΦ hΓ hΦeq hΓeq
    hhalf hΦrange hΦp hΓpos (fun x => (hΓp x).2) (hH 0)
  obtain ⟨hΦl, _, b, hb⟩ := normal_end hΦ hΓ hΦeq hΓeq hs (fun x => (hΓp x).1) hH
  let s := b / Real.sqrt (β : ℝ)
  have hbs : Real.sqrt (β : ℝ) * s = b := mul_div_cancel₀ _ (Real.sqrt_pos.mpr β.property.1).ne'
  have htop : Tendsto (fun x : ℝ => x + s) atTop atTop :=
    tendsto_atTop_add_const_right atTop s tendsto_id
  have hbot : Tendsto (fun x : ℝ => x + s) atBot atBot :=
    tendsto_atBot_add_const_right atBot s tendsto_id
  have hsol : InterfaceSolution β ((fun x => Φ (x + s)), (fun x => Γ (x + s))) := by
    refine ⟨hΦ.comp (contDiff_id.add contDiff_const), hΓ.comp (contDiff_id.add contDiff_const),
      fun x => (second_shift Φ s x).trans (hΦeq _),
      fun x => (second_shift Γ s x).trans (hΓeq _), hΦl.comp hbot,
      ?_, hΦr.comp htop, hΓr.comp htop⟩
    have ht := (hb.comp hbot).sub_const b
    rw [sub_self] at ht
    apply ht.congr'
    exact Eventually.of_forall fun x => by
      simp only [Function.comp_apply, mul_add, hbs, ← add_assoc, add_sub_cancel_right]
  obtain ⟨hc, hsign, _⟩ := interfaceOrbit_characterization β
  have hpair := (hc _).mp hsol
  have hf : (fun x => Φ (x + s)) = (interfaceOrbit β).1 := congrArg Prod.fst hpair
  have hg : (fun x => Γ (x + s)) = (interfaceOrbit β).2 := congrArg Prod.snd hpair
  have hms : m = -s := by
    apply (strictMono_of_deriv_pos fun x => (hsign x).2.2.1).injective
    rw [hm, ← hf]
    simp only [neg_add_cancel, hhalf]
  rw [hms, ← hf, ← hg]
  simp only [add_assoc, neg_add_cancel, add_zero, and_self]

end GiantVortex.Midpoint

end
