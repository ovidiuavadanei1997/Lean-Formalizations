module

public import GiantVortex.JointNormalizedWeberFrames
public import GiantVortex.InterfaceParameterWindow

/-! The jointly continuous normalized Weber frames for the manuscript's actual
compact beta window, including an empty window. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in
theorem exists_actual_joint_weber_frames (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      ∃ d dp : J → ℝ → ℝ,
        Continuous (fun t : J × ℝ => d t.1 t.2) ∧
        Continuous (fun t : J × ℝ => dp t.1 t.2) ∧
        (∀ β x, 0 < d β x) ∧
        ∀ β : J,
          d β K = 1 ∧ Tendsto (d β) atTop (𝓝 0) ∧
          ∀ x ∈ Ici K, HasDerivAt (d β) (dp β x) x ∧
            HasDerivAt (dp β) (((β.val:ℝ)*x^2-(β.val:ℝ))*d β x) x := by
  obtain ⟨b,_a,hb,_ha,_hba,hbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  let m := Real.sqrt (min b 1)
  have hm : 0 < m := Real.sqrt_pos.mpr (lt_min hb zero_lt_one)
  have hm1 : m ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one,by simp⟩
  obtain ⟨K₀,hK₀,hframes⟩ := exists_jointly_continuous_normalized_weber_frames hm
    (hm1.trans (by norm_num : (1:ℝ) ≤ 2))
  refine ⟨K₀,hK₀,?_⟩
  intro K hK
  obtain ⟨d,dp,hdc,hdpc,hpos,hmodel⟩ := hframes K hK
  let ν : J → Icc m 2 := fun β => ⟨Real.sqrt (β.val:ℝ),
    Real.sqrt_le_sqrt ((min_le_left b 1).trans (hbound β.val (subset_closure β.property))),
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by
      simpa only [show (2:ℝ)^2=4 by norm_num] using β.val.property.2.le⟩⟩
  have hν : Continuous ν :=
    (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hpair : Continuous (fun t : J × ℝ => (ν t.1,t.2)) :=
    (hν.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun β => d (ν β),fun β => dp (ν β),hdc.comp hpair,hdpc.comp hpair,
    fun β x => hpos (ν β) x,?_⟩
  intro β
  refine ⟨(hmodel (ν β)).1,(hmodel (ν β)).2.1,?_⟩
  intro x hx
  refine ⟨((hmodel (ν β)).2.2 x hx).2.1,?_⟩
  have hνsq : (ν β:ℝ)^2 = (β.val:ℝ) := Real.sq_sqrt β.val.property.1.le
  simpa only [hνsq] using ((hmodel (ν β)).2.2 x hx).2.2

end GiantVortex
end
