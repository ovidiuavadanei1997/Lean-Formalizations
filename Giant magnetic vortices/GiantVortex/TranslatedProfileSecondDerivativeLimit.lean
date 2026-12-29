module

public import GiantVortex.TranslatedProfileLimit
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

theorem second_derivatives_of_translated_state_limit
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
    ∀ T : ℝ, TendstoUniformlyOn
      (fun j y => (![deriv (deriv (f j)) y,deriv (deriv (g j)) y] : Fin 2 → ℝ))
      (fun y => (![deriv (deriv (fun x => W x 0)) y,
        deriv (deriv (fun x => W x 2)) y] : Fin 2 → ℝ)) atTop (Icc (-T) T) := by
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
  let Qn : ℕ → C(ℝ, (ℝ × ℝ) × (Fin 4 → ℝ)) := fun j =>
    ⟨fun y => (Pn j y,Wn j y),(Pn j).continuous.prodMk (Wn j).continuous⟩
  let Q : C(ℝ, (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    ⟨fun y => (P y,W y),P.continuous.prodMk W.continuous⟩
  have hQ : Tendsto Qn atTop (𝓝 Q) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly
      ((LocalStateLimit.locallyUniformly_of_tendstoUniformlyOn_Icc hPn).prodMk
        (LocalStateLimit.locallyUniformly_of_tendstoUniformlyOn_Icc hWn))
  let Fc : C((ℝ × ℝ) × (Fin 4 → ℝ),Fin 4 → ℝ) := ⟨F,hF⟩
  have hD : Tendsto (fun j => Fc.comp (Qn j)) atTop (𝓝 (Fc.comp Q)) :=
    ((ContinuousMap.continuous_postcomp Fc).tendsto Q).comp hQ
  obtain ⟨_hφC,_hγC,_hvel,heq⟩ :=
    interface_profiles_of_translated_state_limit R hR hRinf βs β hβ f g hf hg hode W hW
  let A : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun z => ![z 1,z 3]
  have hA : UniformContinuous A := by
    apply uniformContinuous_pi.mpr
    intro i
    fin_cases i
    · exact Pi.uniformContinuous_proj _ 1
    · exact Pi.uniformContinuous_proj _ 3
  have htarget : (fun y => A (F (P y,W y))) =
      (fun y => (![deriv (deriv (fun x => W x 0)) y,
        deriv (deriv (fun x => W x 2)) y] : Fin 2 → ℝ)) := by
    funext y
    ext i
    fin_cases i
    · change W y 2 ^ 2 * W y 0 + β * W y 0 * (W y 0 ^ 2 - 1) - 0 * W y 1 =
        deriv (deriv (fun x => W x 0)) y
      simpa only [zero_mul,sub_zero] using (heq y).1.symm
    · change 2 * W y 2 * W y 0 ^ 2 - 0 * W y 3 + 0 ^ 2 * W y 2 =
        deriv (deriv (fun x => W x 2)) y
      simpa only [zero_mul,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,add_zero] using
        (heq y).2.symm
  intro T
  have hfield := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hD
    (Icc (-T) T) isCompact_Icc
  have hacc := hA.comp_tendstoUniformlyOn hfield
  change TendstoUniformlyOn (fun j y => A (F (Pn j y,Wn j y)))
    (fun y => A (F (P y,W y))) atTop (Icc (-T) T) at hacc
  rw [htarget] at hacc
  apply hacc.congr
  filter_upwards [hRinf.eventually (eventually_ge_atTop (2 * |T| + 1))] with j hj
  intro y hy
  have hyhalf : -R j / 2 ≤ y := by linarith only [hj,hy.1,le_abs_self T]
  have hyR : -R j < y := by linarith only [hyhalf,hR j]
  have he := hode j y hyR
  dsimp only [A,F,Pn,Wn,ContinuousMap.coe_mk]
  rw [max_eq_left hyhalf]
  ext i
  fin_cases i
  · change g j y ^ 2 * f j y + βs j * f j y * (f j y ^ 2 - 1) -
      (R j + y)⁻¹ * deriv (f j) y = deriv (deriv (f j)) y
    linarith only [he.1]
  · change 2 * g j y * f j y ^ 2 - (R j + y)⁻¹ * deriv (g j) y +
      ((R j + y)⁻¹) ^ 2 * g j y = deriv (deriv (g j)) y
    linarith only [he.2]

end GiantVortex.ProfileCompactness
end
