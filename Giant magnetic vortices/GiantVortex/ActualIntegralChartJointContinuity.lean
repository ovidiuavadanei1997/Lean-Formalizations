module

public import GiantVortex.ActualJointWeberFrames
public import GiantVortex.HalfLineChartJointContinuity
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineWeightedJetTrace
public import GiantVortex.HalfLineFrameCongruence
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1

/-! Joint trace continuity for the actual phase intervals. The old normalized
frames need no parameter-continuity assumption: normalized Weber uniqueness
identifies them on the ray with the jointly continuous constructed family. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem exists_cutoff_actual_chart_joint_trace (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K, ∀ c p B L ε : ℝ,
      0 < c → 0 ≤ p → 0 ≤ B → 0 ≤ L → 0 < ε →
      p ≤ (c/2)/2*K^2 →
      8*(1/(2*(c/2))+B/(2*(c/2))+(B/(2*(c/2))+1))/(c/2) ≤ L →
      8/(c/2)^2+2/(c/2) ≤ L → 3*(6*L*6*ε+21*L*ε^2) ≤ K →
      let ha : -1 < K := by linarith only [hK₀,hK]
      let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p)
      let S := WithLp 1 (E × E)
      let r := ε*(1+K)^(-p)
      let I := fun β : J =>
        {C : ℝ | |C-(interfaceOrbit β.val).1 (-K)| ≤ (interfaceOrbit β.val).1 (-K)/2}
      let G := fun β : J => (⟨fun x : Ici K => Real.sqrt (β.val:ℝ)*(x:ℝ),
        continuous_const.mul continuous_subtype_val⟩ : C(Ici K,ℝ))
      ∀ dm dmp : J → ℝ → ℝ,
        (∀ β, dm β K = 1 ∧ Tendsto (dm β) atTop (𝓝 0) ∧
          (∀ x ∈ Ici K, 0 < dm β x ∧ HasDerivAt (dm β) (dmp β x) x ∧
            HasDerivAt (dmp β) (((β.val:ℝ)*x^2-(β.val:ℝ))*dm β x) x) ∧
          (∀ x ∈ Ici K, |dmp β x| ≤ B*(1+x)*dm β x) ∧
          (∀ x ∈ Ici K, ∀ t ∈ Ici x,
            dm β t/dm β x ≤ Real.exp (-(2*c)*(t^2-x^2)))) →
      ∀ Z D : J → ℝ → S,
        (∀ β C, C ∈ I β → HasDerivWithinAt (Z β) (D β C) (I β) C) →
        (∀ β C, C ∈ I β → ‖Z β C‖ ≤ r/2) →
        (∀ β C, C ∈ I β → ∀ x,
          HalfLineC1.value (Z β C).fst x = C*dm β x+
            ScalarHalfLine.response (dm β) (companion (dm β) K)
              (HalfLineC1.extend (scalarSourceMap (β.val:ℝ) (G β)
                (HalfLineC1.value (Z β C).fst) (HalfLineC1.value (Z β C).snd))) K x ∧
          HalfLineC1.value (Z β C).snd x = ∫ t in Ici (x:ℝ), (t-x)*
            HalfLineC1.extend (magneticSourceMap (G β)
              (HalfLineC1.value (Z β C).fst) (HalfLineC1.value (Z β C).snd)) t) →
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (Z t.1 t.2))
          {t | t.2 ∈ I t.1} ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (D t.1 t.2))
          {t | t.2 ∈ I t.1} := by
  obtain ⟨K₀,hK₀,hframes⟩ := exists_actual_joint_weber_frames J hJ
  refine ⟨K₀,hK₀,?_⟩
  intro K hK c p B L ε hc hp hB hL hε hcut hLs hLm hlarge ha E S r I G dm dmp hm Z D hD hZn hEq
  have hK1 : 1 ≤ K := hK₀.trans hK
  obtain ⟨d,dp,hdc,hdpc,hpos,hframe⟩ := hframes K hK
  have hid : ∀ β x, K ≤ x → dm β x = d β x ∧ dmp β x = dp β x := by
    intro β
    exact ScalarHalfLine.normalized_weber_frames_eq β.val.property.1
      (fun x hx => ⟨((hm β).2.2.1 x hx).2.1.hasDerivWithinAt,
        ((hm β).2.2.1 x hx).2.2.hasDerivWithinAt⟩)
      (fun x hx => ⟨((hframe β).2.2 x hx).1.hasDerivWithinAt,
        ((hframe β).2.2 x hx).2.hasDerivWithinAt⟩)
      (fun x hx => ((hm β).2.2.1 x hx).1)
      (hm β).2.1 (hframe β).2.1 (hm β).1 (hframe β).1
  have hratio : ∀ β x, K ≤ x → ∀ t, x ≤ t →
      d β t/d β x ≤ Real.exp (-(2*c)*(t^2-x^2)) := by
    intro β x hx t ht
    rw [← (hid β t (hx.trans ht)).1,← (hid β x hx).1]
    exact (hm β).2.2.2.2 x hx t ht
  have hjet : ∀ β x, K ≤ x → |dp β x| ≤ B*(1+x)*d β x := by
    intro β x hx
    rw [← (hid β x hx).1,← (hid β x hx).2]
    exact (hm β).2.2.2.1 x hx
  have hEq' : ∀ β C, C ∈ I β → ∀ x,
      HalfLineC1.value (Z β C).fst x = C*d β x+
        ScalarHalfLine.response (d β) (companion (d β) K)
          (HalfLineC1.extend (scalarSourceMap (β.val:ℝ) (G β)
            (HalfLineC1.value (Z β C).fst) (HalfLineC1.value (Z β C).snd))) K x ∧
      HalfLineC1.value (Z β C).snd x = ∫ t in Ici (x:ℝ), (t-x)*
        HalfLineC1.extend (magneticSourceMap (G β)
          (HalfLineC1.value (Z β C).fst) (HalfLineC1.value (Z β C).snd)) t := by
    intro β C hC x
    refine ⟨?_,(hEq β C hC x).2⟩
    rw [(hEq β C hC x).1,(hid β x x.property).1,
      ScalarHalfLine.normalized_response_eqOn (fun _ hx => (hid β _ hx).1) x.property]
  have hs : ∀ β, UniqueDiffOn ℝ (I β) := by
    intro β
    have hph : 0 < (interfaceOrbit β.val).1 (-K) := ((interfaceOrbit_characterization β.val).2.1 (-K)).1
    have heq : I β = Icc ((interfaceOrbit β.val).1 (-K)/2) (3*(interfaceOrbit β.val).1 (-K)/2) := by
      ext C
      simp only [I,mem_ofPred_eq,abs_le,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
    rw [heq]
    exact uniqueDiffOn_Icc (by linarith only [hph])
  let Ω : Set (J × ℝ) := {t | t.2 ∈ I t.1}
  let b : Ω → J := fun t => t.val.1
  have hbc : Continuous b := continuous_fst.comp continuous_subtype_val
  have hβc : Continuous (fun t : Ω => (b t).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hbc)
  have hlift : Continuous (fun t : Ω × ℝ => (b t.1,t.2)) :=
    (hbc.comp continuous_fst).prodMk continuous_snd
  have hG : ∀ β x, |G β x| ≤ 6*(1+(x:ℝ)) := by
    intro β x
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK1).trans x.property
    have hsqrt : Real.sqrt (β.val:ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by
      simpa only [show (2:ℝ)^2=4 by norm_num] using β.val.property.2.le⟩
    change |Real.sqrt (β.val:ℝ)*(x:ℝ)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)]
    nlinarith only [mul_le_mul_of_nonneg_right hsqrt hx,hx]
  have hGc : Continuous (fun t : Ω × Ici K => G (b t.1) t.2) :=
    ((Real.continuous_sqrt.comp hβc).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨Iw,hIw,hIwn⟩ := HalfLineGaussian.exists_rate_inclusion (zero_le_one.trans hK1)
    (by linarith only [hc] : c/2 ≤ c) (p := p)
  obtain ⟨Q,hQ,hQn⟩ := exists_sum_pair_inclusion Iw hIwn
  have hcont := continuous_halfLine_chart_and_derivative hK1 hc
    (by linarith only [hc] : 0 < c/2) (by linarith only [hc] : c/2 < c) hp hcut hB
    (by norm_num : (0:ℝ) ≤ 6) hε hL hLs hLm hlarge
    (fun t : Ω => (b t).val.val) hβc
    (fun t => (abs_of_pos (b t).val.property.1).trans_le (b t).val.property.2.le)
    (fun t => d (b t)) (fun t => dp (b t))
    (fun t x => ((b t).val:ℝ)*x^2-((b t).val:ℝ)) (hdc.comp hlift) (hdpc.comp hlift)
    (fun t x => hpos (b t) x)
    (fun t x hx => ((hframe (b t)).2.2 x hx).1.hasDerivWithinAt)
    (fun t x hx => ((hframe (b t)).2.2 x hx).2.hasDerivWithinAt)
    (fun t => (hframe (b t)).1) (fun t => hratio (b t)) (fun t => hjet (b t))
    (fun t => G (b t)) hGc (fun t => hG (b t)) (fun t => I (b t)) (fun t => hs (b t))
    (fun t => t.val.2) (continuous_snd.comp continuous_subtype_val) (fun t => t.property)
    Iw hIw Q hQ hQn (fun t => Z (b t)) (fun t => D (b t))
    (fun t => hD (b t)) (fun t => hZn (b t)) (fun t => hEq' (b t))
  have htrace : ∀ z : S, HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (Q z) =
      HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ z := by
    intro z
    rw [HalfLineC1.leftTraceCLM_apply,HalfLineC1.leftTraceCLM_apply,(hQ z).1,(hQ z).2]
    simp only [(hIw z.fst ⟨K,le_rfl⟩).1,(hIw z.fst ⟨K,le_rfl⟩).2,
      (hIw z.snd ⟨K,le_rfl⟩).1,(hIw z.snd ⟨K,le_rfl⟩).2]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩).continuous.comp hcont.1).congr
      (fun t => htrace (Z (b t) t.val.2))
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩).continuous.comp hcont.2).congr
      (fun t => htrace (D (b t) t.val.2))

end GiantVortex.NonlinearLeft
end
