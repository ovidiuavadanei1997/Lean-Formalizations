module

public import GiantVortex.Frozen.InterfaceLeftLineV1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The certified normalized left line controls every sharp-admissible
global Jacobi jet by its scalar coordinate, including zero amplitudes. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_left_jacobi_relative_bound
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ B : ℝ, 1 ≤ K₀ ∧ 0 < B ∧ ∀ K ≥ K₀, ∀ β ∈ J,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
      (∃ A : ℝ, Tendsto (fun y => U.1 y /
        (|y|^((Real.sqrt (β:ℝ)-1)/2)*Real.exp (-Real.sqrt (β:ℝ)*y^2/2))) atBot (𝓝 A)) →
      Tendsto U.2 atBot (𝓝 0) → Tendsto (deriv U.2) atBot (𝓝 0) →
      |U.1 (-K)|+|U.2 (-K)|+|deriv U.1 (-K)|+|deriv U.2 (-K)| ≤
        B*(1+K)^2*|U.1 (-K)| := by
  obtain ⟨Y,hY,c,hc,C,hC,hline⟩ := interface_left_line J hJ
  refine ⟨max 1 Y,4+3*C,le_max_left _ _,by linarith only [hC],?_⟩
  intro K hK β hβ U hU hratio hmag hmagp
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  obtain ⟨ell,_hellc,hell⟩ := hline K ((le_max_right _ _).trans hK)
  obtain ⟨he0,hspace,_hdim,he1,he2,he3⟩ := hell ⟨β,hβ⟩
  let v : Fin 4 → ℝ := ![U.1 (-K),U.2 (-K),deriv U.1 (-K),deriv U.2 (-K)]
  have hv : v ∈ (Submodule.span ℝ ({ell ⟨β,hβ⟩} : Set (Fin 4 → ℝ))) := by
    change v ∈ (Submodule.span ℝ ({ell ⟨β,hβ⟩} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))
    rw [← hspace]
    exact ⟨U,hU,hratio,hmag,hmagp,rfl⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv
  have ha0 : a = U.1 (-K) := by
    simpa only [Pi.smul_apply,smul_eq_mul,he0,mul_one,v,Matrix.cons_val_zero] using
      congrArg (fun z : Fin 4 → ℝ => z 0) ha
  have hcoords (i : Fin 4) : v i = U.1 (-K)*ell ⟨β,hβ⟩ i := by
    rw [← ha,ha0]
    rfl
  have hexp : Real.exp (-c*K^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg K))
  have he1C : |ell ⟨β,hβ⟩ 1| ≤ C := he1.trans (mul_le_of_le_one_right hC.le hexp)
  have he3C : |ell ⟨β,hβ⟩ 3| ≤ C := he3.trans (mul_le_of_le_one_right hC.le hexp)
  have hs : 0 ≤ Real.sqrt (β:ℝ) ∧ Real.sqrt (β:ℝ) ≤ 2 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [β.property.2]⟩⟩
  have hfrac : |(Real.sqrt (β:ℝ)-1)/(2*K)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by linarith only [hK1] : 0 < 2*K)]
    apply (div_le_iff₀ (by linarith only [hK1] : 0 < 2*K)).mpr
    rw [one_mul,abs_le]
    constructor <;> linarith only [hs.1,hs.2,hK1]
  have hcube : C/K^3 ≤ C := div_le_self hC.le (one_le_pow₀ hK1)
  have he2C : |ell ⟨β,hβ⟩ 2| ≤ 2*K+1+C := by
    have hh : |Real.sqrt (β:ℝ)*K-(Real.sqrt (β:ℝ)-1)/(2*K)| ≤
        |Real.sqrt (β:ℝ)*K|+|(Real.sqrt (β:ℝ)-1)/(2*K)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (Real.sqrt (β:ℝ)*K) (-((Real.sqrt (β:ℝ)-1)/(2*K)))
    rw [abs_of_nonneg (mul_nonneg hs.1 (zero_le_one.trans hK1))] at hh
    have htri := abs_add_le (ell ⟨β,hβ⟩ 2-(Real.sqrt (β:ℝ)*K-(Real.sqrt (β:ℝ)-1)/(2*K)))
      (Real.sqrt (β:ℝ)*K-(Real.sqrt (β:ℝ)-1)/(2*K))
    rw [sub_add_cancel] at htri
    linarith only [htri,hh,he2,hfrac,hcube,mul_le_mul_of_nonneg_right hs.2 (zero_le_one.trans hK1)]
  have hpoly : 1+C+(2*K+1+C)+C ≤ (4+3*C)*(1+K)^2 := by
    have hsq : 1+K ≤ (1+K)^2 := by nlinarith only [hK1]
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4+3*C by linarith only [hC])
    have hCK := mul_nonneg hC.le (zero_le_one.trans hK1)
    nlinarith only [hmul,hCK,hK1]
  have hsum : |ell ⟨β,hβ⟩ 0|+|ell ⟨β,hβ⟩ 1|+
      |ell ⟨β,hβ⟩ 2|+|ell ⟨β,hβ⟩ 3| ≤ (4+3*C)*(1+K)^2 := by
    rw [he0,abs_one]
    exact (add_le_add (add_le_add (add_le_add le_rfl he1C) he2C) he3C).trans hpoly
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (U.1 (-K)))
  rw [mul_add,mul_add,mul_add,← abs_mul,← abs_mul,← abs_mul,← abs_mul,
    ← hcoords 0,← hcoords 1,← hcoords 2,← hcoords 3] at h
  exact h.trans_eq (mul_comm _ _)

end GiantVortex.NonlinearLeft
end
