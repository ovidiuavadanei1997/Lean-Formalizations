module

public import GiantVortex.HalfLineNonlinearLeftSources

/-! Polynomial source families preserve joint continuity on spatial windows,
with one forcing bound for every uniformly bounded strong input family. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

set_option backward.isDefEq.respectTransparency false in
theorem continuous_source_families {A : Type*} [TopologicalSpace A] {K : ℝ}
    (β : A → ℝ) (G φ h : A → C(Ici K,ℝ))
    (hβ : Continuous β) (hG : Continuous (fun t : A × Ici K => G t.1 t.2))
    (hφ : Continuous (fun t : A × Ici K => φ t.1 t.2))
    (hh : Continuous (fun t : A × Ici K => h t.1 t.2)) :
    Continuous (fun t : A × Ici K => scalarSourceMap (β t.1) (G t.1) (φ t.1) (h t.1) t.2) ∧
    Continuous (fun t : A × Ici K => magneticSourceMap (G t.1) (φ t.1) (h t.1) t.2) := by
  constructor
  · exact ((((hG.const_mul 2).mul hh).add (hh.pow 2)).add
      ((hβ.comp continuous_fst).mul (hφ.pow 2))).mul hφ
  · exact ((hG.add hh).mul (hφ.pow 2)).const_mul 2

set_option backward.isDefEq.respectTransparency false in
theorem exists_uniform_source_family_bounds {A : Type*} {K c p B r : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (β : A → ℝ) (hβ : ∀ a, |β a| ≤ 4)
    (G : A → C(Ici K,ℝ)) (hG : ∀ a x, |G a x| ≤ B*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    ∀ φ h : A → HalfLineC1.Jet K w dw,
      (∀ a, ‖φ a‖+‖h a‖ ≤ r) →
      ∃ Hs Hm : ℝ, 0 ≤ Hs ∧ 0 ≤ Hm ∧
        (∀ a x, |scalarSourceMap (β a) (G a) (HalfLineC1.value (φ a)) (HalfLineC1.value (h a)) x| ≤ Hs*dw x) ∧
        (∀ a x, |magneticSourceMap (G a) (HalfLineC1.value (φ a)) (HalfLineC1.value (h a)) x| ≤ Hm*dw x) := by
  intro ha w dw φ h hn
  let W := (1+K)^p
  let Cs := 2*B*W*r+15*W^2*r^2/K
  let Cm := 4*B*W*r+6*W^2*r^2/K
  have hCs : 0 ≤ Cs := by dsimp [Cs,W]; positivity
  have hCm : 0 ≤ Cm := by dsimp [Cm,W]; positivity
  have hb : ∀ a x,
      |scalarSourceMap (β a) (G a) (HalfLineC1.value (φ a)) (HalfLineC1.value (h a)) x| ≤ Cs*(‖φ a‖+‖h a‖)*dw x ∧
      |magneticSourceMap (G a) (HalfLineC1.value (φ a)) (HalfLineC1.value (h a)) x| ≤ Cm*(‖φ a‖+‖h a‖)*dw x := by
    intro a x
    have hh := halfLine_source_sub_bounds hK hc hcut hB hr (hβ a) (G a) (hG a)
      (φ a) (h a) 0 0 (hn a) (by simpa only [norm_zero,zero_add] using hr) x
    simpa only [HalfLineC1.value_zero,scalarSourceMap_zero,magneticSourceMap_zero,
      ContinuousMap.zero_apply,sub_zero] using hh
  exact ⟨Cs*r,Cm*r,mul_nonneg hCs hr,mul_nonneg hCm hr,
    fun a x => (hb a x).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn a) hCs) (HalfLineGaussian.derivativeWeight_pos ha c p x).le),
    fun a x => (hb a x).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn a) hCm) (HalfLineGaussian.derivativeWeight_pos ha c p x).le)⟩

end GiantVortex.NonlinearLeft
end
