module

public import GiantVortex.RightTangentVariation
public import GiantVortex.RightTangentRank

/-! Identification of the derivative at zero with the signed stable modes.
The coordinate order of the chart is (G,H), whereas the order of the
normalized physical Jacobi modes in Lemma 3.5 is (H,G). -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open InterfaceJostGlobalExtension

@[expose] def tangentPlane (T : ℝ × ℝ → ExteriorC2Space β K) (Z : Modes β) : Prop :=
  let L := fderiv ℝ (fun t => cauchyTrace (T t)) 0
  (∀ a, ∀ y : Ici (K:ℝ), variationState (d1 T 0 a) y =
    a.1 • cauchyState β (Z 1) y - a.2 • cauchyState β (Z 0) y) ∧
  L (1,0) = cauchyState β (Z 1) K ∧ L (0,1) = -cauchyState β (Z 0) K ∧
  Set.range L = interfaceRightData β K ∧
  Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧ Function.Injective L

theorem identify_tangent {b ρ : ℝ} {a : ℝ × ℝ}
    {T : ℝ × ℝ → ExteriorC2Space β K} {Z : Modes β}
    (hρ : 0 < ρ) (hK : 1 ≤ (K:ℝ)) (hb : 0 < b)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (ht : chartOn β K none a b T) (hu : basePoint T)
    (hz : spansRight Z K) (hr : classifiesRay Z K) : tangentPlane T Z := by
  let L := fderiv ℝ (fun t => cauchyTrace (T t)) 0
  have he (h : ℝ × ℝ) (y : Ici (K:ℝ)) : variationState (d1 T 0 h) y =
      h.1 • cauchyState β (Z 1) y - h.2 • cauchyState β (Z 0) y := by
    obtain ⟨hc,hm⟩ := jacobi_variations hρ hK hb hg ht hu.1 h
    exact hr _ h hc hm y
  have hl (h : ℝ × ℝ) : L h =
      h.1 • cauchyState β (Z 1) K - h.2 • cauchyState β (Z 0) K :=
    (derivative_trace ht.1 zero_mem_disk h).trans (he h ⟨K,le_rfl⟩)
  have eg : L (1,0) = cauchyState β (Z 1) K := by
    rw [hl]
    simp only [one_smul,zero_smul,sub_zero]
  have eh : L (0,1) = -cauchyState β (Z 0) K := by
    rw [hl]
    simp only [zero_smul,one_smul,zero_sub]
  exact ⟨he,eg,eh,signed_frame_range hz L hl⟩

theorem uniform_planar_identification (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ B : ℝ, 0 < B ∧ ∃ S : ℝ, 1 ≤ S ∧ ∀ β ∈ J,
      ∃ Z : Modes β, normalizedModes Z ∧
        ∀ K : Ioi (0:ℝ), S ≤ (K:ℝ) → spansRight Z K ∧
        ∀ g h b : ℝ, limits β g h → B ≤ b → ∀ T, chartOn β K none (g,h) b T →
          basePoint T ∧ tangentPlane T Z := by
  obtain ⟨B,hB,hbase⟩ := uniform_base_point J hJ
  obtain ⟨S,hS,hframe⟩ := uniform_frames J hJ
  obtain ⟨hρ,hgap⟩ := margin_spec J hJ
  refine ⟨B,hB,S,hS,?_⟩
  intro β hβ
  obtain ⟨Z,hZ,hz,hr⟩ := hframe β hβ
  refine ⟨Z,hZ,?_⟩
  intro K hK
  have hp := hz K hK
  refine ⟨hp,?_⟩
  intro g h b hl hb T ht
  have hu := hbase β hβ K (hS.trans hK) g h b hl hb T ht
  exact ⟨hu,identify_tangent hρ (hS.trans hK) (hB.trans_le hb) (hgap β hβ) ht hu hp (hr K)⟩

end GiantVortex.RightTail
end
