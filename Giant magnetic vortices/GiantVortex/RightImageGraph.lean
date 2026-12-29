module

public import GiantVortex.RightControlCanonical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.NormNum

/-! The projected trace in Lemma 8.5. The segment estimate gives a single
inverse on the projected image. The local inverse theorem gives its C²
regularity, so the two remaining trace coordinates form a graph. -/

public section
open Set Filter Function
open scoped Topology
namespace GiantVortex.RightTail

private theorem disk_inverse {F : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ 2 F disk) (hi : InjOn F disk)
    (hd : ∀ z ∈ disk, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt F L.toContinuousLinearMap z) :
    IsOpen (F '' disk) ∧ ContDiffOn ℝ 2 (invFunOn F disk) (F '' disk) :=
  have h (z : ℝ × ℝ) (hz : z ∈ disk) :
      F '' disk ∈ 𝓝 (F z) ∧ ContDiffAt ℝ 2 (invFunOn F disk) (F z) :=
    let ⟨L,hL⟩ := hd z hz
    have hn := disk_open.mem_nhds hz
    have hc := hf.contDiffAt hn
    have hs := hc.hasStrictFDerivAt' hL (by norm_num)
    have he : ∀ᶠ w in 𝓝 z, invFunOn F disk (F w) = w :=
      (eventually_mem_set.mpr hn).mono fun _ hw => hi.leftInvOn_invFunOn hw
    ⟨hs.map_nhds_eq_of_equiv ▸ image_mem_map (m := F) hn,
      (hc.to_localInverse hL (by norm_num)).congr_of_eventuallyEq (hs.localInverse_unique he)⟩
  ⟨isOpen_iff_mem_nhds.mpr fun _ ⟨z,hz,he⟩ => he ▸ (h z hz).1,
    fun _ ⟨z,hz,he⟩ => he ▸ (h z hz).2.contDiffWithinAt⟩

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}
  {T : ℝ × ℝ → ExteriorC2Space β K} {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}

private theorem eq_of_projection_eq (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7)
    {x y : ℝ × ℝ} {a b : Fin 4 → ℝ}
    (he : ‖scaledProjection β K a - scaledProjection β K b - M (x-y)‖ ≤ 1/4 * ‖x-y‖)
    (hp : projection a = projection b) : x = y :=
  have hs : scaledProjection β K a = scaledProjection β K b := congrArg (scaling β K) hp
  sub_eq_zero.mp (norm_le_zero_iff.mp
    ((absorb_segment hi he).trans_eq (by rw [hs,sub_self,norm_zero,mul_zero])))

private theorem projected_derivative_equiv (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7)
    (ho : ∀ z ∈ disk, ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/4)
    (z : ℝ × ℝ) (hz : z ∈ disk) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt (projection ∘ traceMap T) L.toContinuousLinearMap z :=
  let L := projection.comp (fderiv ℝ (traceMap T) z)
  have hL : HasFDerivAt (projection ∘ traceMap T) L z :=
    projection.hasFDerivAt.comp z
      ((ht.contDiffAt (disk_open.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hj : Injective L := fun x y hxy =>
    have he : ‖scaledDerivative T z (x-y) - M (x-y)‖ ≤ 1/4 * ‖x-y‖ :=
      (scaledDerivative T z - M.toContinuousLinearMap).le_of_opNorm_le (ho z hz) (x-y)
    eq_of_projection_eq (β := β) (K := K) (a := fderiv ℝ (traceMap T) z x)
      (b := fderiv ℝ (traceMap T) z y) hi (by rw [map_sub] at he; exact he) hxy
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hj).toContinuousLinearEquiv,hL⟩

private theorem trace_coordinates {a b : Fin 4 → ℝ} (hp : projection a = projection b)
    (he : (a 2,a 3) = (b 2,b 3)) : a = b :=
  funext (Fin.cases (neg_inj.mp (congrArg Prod.snd hp)) <|
    Fin.cases (congrArg Prod.fst hp) <| Fin.cases (congrArg Prod.fst he) <|
      Fin.cases (congrArg Prod.snd he) (fun i => Fin.elim0 i))

/-- Each controlled trace image is a C² graph over the open set in the
unscaled projected coordinates of Lemma 8.5. -/
theorem trace_graph (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7)
    (ho : ∀ z ∈ disk, ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/4) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 2 g V ∧
      (traceMap T '' disk) =
        {x : Fin 4 → ℝ | (x 1, -x 0) ∈ V ∧ (x 2,x 3) = g (x 1, -x 0)} :=
  let F := projection ∘ traceMap T
  let S := fun z => scaledProjection β K (traceMap T z)
  have hs : ContDiffOn ℝ 2 S disk := ht.continuousLinearMap_comp (scaledProjection β K)
  have hd (z : ℝ × ℝ) (hz : z ∈ disk) :
      ‖fderiv ℝ S z - M.toContinuousLinearMap‖ ≤ 1/4 := by
    unfold S
    rw [scaled_fderiv ht hz]
    exact ho z hz
  have hj : InjOn F disk := fun _ hz _ hw hp =>
    eq_of_projection_eq hi (segment_error (by norm_num) hs hd hz hw) hp
  have hv := disk_inverse (ht.continuousLinearMap_comp projection) hj
    (projected_derivative_equiv ht hi ho)
  let Q : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)
  let g := Q ∘ (traceMap T ∘ invFunOn F disk)
  have hg : ContDiffOn ℝ 2 g (F '' disk) :=
    (ht.comp hv.2 (surjOn_image F disk).mapsTo_invFunOn).continuousLinearMap_comp Q
  have hleft (z : ℝ × ℝ) (hz : z ∈ disk) : Q (traceMap T z) = g (F z) :=
    congrArg (Q ∘ traceMap T) (hj.leftInvOn_invFunOn hz).symm
  ⟨F '' disk,hv.1,g,hg,Set.ext fun x =>
    ⟨fun ⟨z,hz,he⟩ => he ▸ And.intro (mem_image_of_mem F hz) (hleft z hz),
      fun ⟨hx,he⟩ => ⟨invFunOn F disk (projection x),invFunOn_mem hx,
        trace_coordinates (invFunOn_eq hx) he.symm⟩⟩⟩

end GiantVortex.RightTail
end
