module

public import GiantVortex.RightComparisonCanonical
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The summed multi-index form, with both coordinate directions and the
mixed derivative, applied directly to the difference of the charts. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def jetSum (W : E → ℝ) (F : ℝ × ℝ → E) (z x y : ℝ × ℝ) :=
  W (F z) + W (d1 F z x) + W (d1 F z y) +
    W (d2 F z x x) + W (d2 F z x y) + W (d2 F z y y)

theorem jetSum_le {W : E → ℝ} {F : ℝ × ℝ → E} {C : ℝ} {z x y : ℝ × ℝ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h₀ : W (F z) ≤ C)
    (h₁ : ∀ h, ‖h‖ ≤ 1 → W (d1 F z h) ≤ C)
    (h₂ : ∀ h k, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → W (d2 F z h k) ≤ C) :
    jetSum W F z x y ≤ 6*C := by
  unfold jetSum
  linarith only [h₀,h₁ x hx,h₁ y hy,h₂ x x hx hx,h₂ x y hx hy,h₂ y y hy hy]

theorem difference_derivatives {U V : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 U z) (hv : ContDiffAt ℝ 2 V z) :
    (∀ x, d1 (fun t => U t - V t) z x = d1 U z x - d1 V z x) ∧
    ∀ x y, d2 (fun t => U t - V t) z x y = d2 U z x y - d2 V z x y := by
  have hd {t : ℝ × ℝ} (h : ContDiffAt ℝ 2 U t) (k : ContDiffAt ℝ 2 V t) (x : ℝ × ℝ) :
      d1 (fun s => U s - V s) t x = d1 U t x - d1 V t x :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L x)
      (fderiv_fun_sub (h.differentiableAt (by norm_num)) (k.differentiableAt (by norm_num)))
  refine ⟨hd hu hv,?_⟩
  intro x y
  have he : (fun t => d1 (fun s => U s - V s) t x) =ᶠ[𝓝 z]
      (fun t => d1 U t x - d1 V t x) :=
    ((hu.eventually (by norm_num)).and (hv.eventually (by norm_num))).mono fun _ ht =>
      hd ht.1 ht.2 x
  have diff {F : ℝ × ℝ → E} (h : ContDiffAt ℝ 2 F z) :
      DifferentiableAt ℝ (fun t => d1 F t x) z :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const x)
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L y)
    ((he.fderiv_eq (𝕜 := ℝ)).trans (fderiv_fun_sub (diff hu) (diff hv)))

theorem summed_comparison {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {R C : ℝ}
    {U V : ℝ × ℝ → ExteriorC2Space β K}
    (hu : ContDiffOn ℝ 2 U disk) (hv : ContDiffOn ℝ 2 V disk) (hc : compared R C U V) :
    let F := fun t => U t - V t
    let T := fun t => cauchyTrace (U t) - cauchyTrace (V t)
    (⨆ z : disk, jetSum (wNorm R) F z (1,0) (0,1)) ≤ 6*C ∧
    (⨆ z : disk, jetSum norm T z (1,0) (0,1)) ≤ 6*C / (R+(K:ℝ)) ∧
    6*C / (R+(K:ℝ)) ≤ 6*C / R := by
  intro F T
  have hz : (0 : ℝ × ℝ) ∈ disk := by norm_num [disk]
  let _ : Nonempty disk := ⟨⟨0,hz⟩⟩
  have hx : ‖((1,0) : ℝ × ℝ)‖ ≤ 1 := by norm_num [Prod.norm_def]
  have hy : ‖((0,1) : ℝ × ℝ)‖ ≤ 1 := by norm_num [Prod.norm_def]
  refine ⟨ciSup_le ?_,ciSup_le ?_,?_⟩
  · intro z
    have ho : IsOpen disk :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hn := ho.mem_nhds z.property
    obtain ⟨he,hf⟩ := difference_derivatives (hu.contDiffAt hn) (hv.contDiffAt hn)
    obtain ⟨h₀,h₁,h₂⟩ := hc.1 z z.property
    refine jetSum_le hx hy h₀ ?_ ?_
    · intro h hh
      exact (congrArg (wNorm R) (he h)).trans_le (h₁ h hh)
    · intro h k hh hk
      exact (congrArg (wNorm R) (hf h k)).trans_le (h₂ h k hh hk)
  · intro z
    obtain ⟨_,h₀,h₁,h₂⟩ := hc.2 z z.property
    exact (jetSum_le (F:=T) (z:=z.val) (W:=norm) hx hy h₀ h₁ h₂).trans_eq (by ring)
  · rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hc.2 0 hz).1 (by norm_num)

end GiantVortex.RightTail
end
