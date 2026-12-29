module

public import GiantVortex.ProfileStateLocalCalculus
public import GiantVortex.EventualLocalStateLimit
public import GiantVortex.ClampedRadiusReciprocal
public import GiantVortex.InterfaceStateRegularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! A limit of literal translated radial equations solves the interface
equations. The reciprocal curvature coefficients vanish uniformly, and the
velocity coordinates become the actual derivatives of the limit profiles. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ProfileCompactness

theorem interface_profiles_of_translated_state_limit
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hRinf : Tendsto R atTop atTop)
    (βs : ℕ → ℝ) (β : ℝ) (hβ : Tendsto βs atTop (𝓝 β))
    (f g : ℕ → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ 2 (f j) (Ioi (-R j)))
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) (Ioi (-R j)))
    (hode : ∀ j y, -R j < y →
      deriv (deriv (f j)) y + (R j + y)⁻¹ * deriv (f j) y =
        g j y ^ 2 * f j y + βs j * f j y * (f j y ^ 2 - 1) ∧
      deriv (deriv (g j)) y + (R j + y)⁻¹ * deriv (g j) y -
        ((R j + y)⁻¹) ^ 2 * g j y = 2 * g j y * f j y ^ 2)
    (W : C(ℝ, Fin 4 → ℝ))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun j y => (![f j y, deriv (f j) y, g j y, deriv (g j) y] : Fin 4 → ℝ))
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) :
    ContDiff ℝ 2 (fun y => W y 0) ∧ ContDiff ℝ 2 (fun y => W y 2) ∧
      (∀ y, deriv (fun x => W x 0) y = W y 1 ∧ deriv (fun x => W x 2) y = W y 3) ∧
      ∀ y, deriv (deriv (fun x => W x 0)) y =
        W y 2 ^ 2 * W y 0 + β * W y 0 * (W y 0 ^ 2 - 1) ∧
        deriv (deriv (fun x => W x 2)) y = 2 * W y 2 * W y 0 ^ 2 := by
  let Wn : ℕ → C(ℝ, Fin 4 → ℝ) := fun j =>
    ⟨fun y => ![f j (max y (-R j / 2)), deriv (f j) (max y (-R j / 2)),
        g j (max y (-R j / 2)), deriv (g j) (max y (-R j / 2))],
      ProfileStateCalculus.continuous_pair_state_clamp (hf j) (hg j)
        (by linarith only [hR j])⟩
  let Pn : ℕ → C(ℝ, ℝ × ℝ) := fun j =>
    ⟨fun y => (βs j, (R j + max y (-R j / 2))⁻¹),
      continuous_const.prodMk (continuous_clamped_reciprocal (hR j))⟩
  let P : C(ℝ, ℝ × ℝ) := ⟨fun _ => (β,0), continuous_const⟩
  let F : (ℝ × ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z =>
    ![z.2 1, z.2 2 ^ 2 * z.2 0 + z.1.1 * z.2 0 * (z.2 0 ^ 2 - 1) - z.1.2 * z.2 1,
      z.2 3, 2 * z.2 2 * z.2 0 ^ 2 - z.1.2 * z.2 3 + z.1.2 ^ 2 * z.2 2]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp only [F,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.tail_cons,Matrix.head_cons] <;> fun_prop
  have hPn : ∀ T : ℝ, TendstoUniformlyOn
      (fun j => (Pn j : ℝ → ℝ × ℝ)) (P : ℝ → ℝ × ℝ) atTop (Icc (-T) T) := by
    intro T V hV
    exact (((hβ.tendstoUniformly_const.tendstoUniformlyOn).prodMk
      (tendstoUniformly_clamped_reciprocal R hR hRinf).tendstoUniformlyOn) V hV).diag_of_prod
  have hWn : ∀ T : ℝ, TendstoUniformlyOn
      (fun j => (Wn j : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T) := by
    intro T
    apply (hW T).congr
    filter_upwards [hRinf.eventually (eventually_ge_atTop (2 * |T| + 1))] with j hj
    intro y hy
    have hmax : max y (-R j / 2) = y :=
      max_eq_left (by linarith only [hj,hy.1,le_abs_self T])
    simp only [Wn,ContinuousMap.coe_mk,hmax]
  have hWode : ∀ T : ℝ, ∀ᶠ j in atTop, ∀ y ∈ Ioo (-T) T,
      HasDerivAt (Wn j : ℝ → Fin 4 → ℝ) (F (Pn j y,Wn j y)) y := by
    intro T
    filter_upwards [hRinf.eventually (eventually_ge_atTop (2 * |T| + 1))] with j hj
    intro y hy
    have hyhalf : -R j / 2 < y := by linarith only [hj,hy.1,le_abs_self T]
    have hyR : -R j < y := by linarith only [hyhalf,hR j]
    have hD := ProfileStateCalculus.hasDerivAt_pair_state
      ((hf j).contDiffAt (Ioi_mem_nhds hyR)) ((hg j).contDiffAt (Ioi_mem_nhds hyR))
    have he := hode j y hyR
    have hvec : (![deriv (f j) y, deriv (deriv (f j)) y,
        deriv (g j) y, deriv (deriv (g j)) y] : Fin 4 → ℝ) = F (Pn j y,Wn j y) := by
      dsimp only [F,Pn,Wn,ContinuousMap.coe_mk]
      rw [max_eq_left hyhalf.le]
      ext i
      fin_cases i
      · rfl
      · change deriv (deriv (f j)) y =
          g j y ^ 2 * f j y + βs j * f j y * (f j y ^ 2 - 1) - (R j + y)⁻¹ * deriv (f j) y
        linarith only [he.1]
      · rfl
      · change deriv (deriv (g j)) y =
          2 * g j y * f j y ^ 2 - (R j + y)⁻¹ * deriv (g j) y + ((R j + y)⁻¹) ^ 2 * g j y
        linarith only [he.2]
    rw [hvec] at hD
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hyhalf] with x hx
    simp only [Wn,ContinuousMap.coe_mk,max_eq_left (le_of_lt hx)]
  have hlimit := LocalStateLimit.hasDerivAt_of_eventual_local_field_limit F hF Pn P Wn W hPn hWn hWode
  apply InterfaceStateRegularity.profiles_of_interface_state β (W : ℝ → Fin 4 → ℝ)
  intro y
  simpa only [F,P,ContinuousMap.coe_mk,zero_mul,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    sub_zero,add_zero] using hlimit y

end GiantVortex.ProfileCompactness
end
