module

public import GiantVortex.RightTangentCanonical

/-! Convexity of the amplitude disk and the segment integral in the
parameter control argument of Lemma 8.5. -/

public section
open Set
namespace GiantVortex.RightTail

theorem disk_convex : Convex ℝ disk :=
  have hs : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  have hx : ConvexOn ℝ univ (fun z : ℝ × ℝ => z.1 ^ 2) :=
    hs.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)
  have hy : ConvexOn ℝ univ (fun z : ℝ × ℝ => z.2 ^ 2) :=
    hs.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)
  by simpa only [disk, mem_univ, true_and, Pi.add_apply] using (hx.add hy).convex_lt 1

private theorem segment_mem_disk {z w : ℝ × ℝ} (hz : z ∈ disk) (hw : w ∈ disk)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : w + t • (z - w) ∈ disk :=
  disk_convex.add_smul_sub_mem hw hz ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ × ℝ → E} {M : (ℝ × ℝ) →L[ℝ] E}

/-- Integrate the derivative of the map minus its fixed linear part along
the straight segment between the two parameter points. -/
theorem segment_identity (hf : ContDiffOn ℝ 2 F disk) {z w : ℝ × ℝ}
    (hz : z ∈ disk) (hw : w ∈ disk) :
    F z - F w = M (z - w) +
      ∫ t : ℝ in 0..1, (fderiv ℝ F (w + t • (z - w)) - M) (z - w) :=
  let γ : ℝ → ℝ × ℝ := fun t => w + t • (z - w)
  have hγ (t : ℝ) : HasDerivAt γ (z - w) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z - w)).const_add w
  have hF (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ 2 F (γ t) :=
    hf.contDiffAt (disk_open.mem_nhds (segment_mem_disk hz hw ht))
  let R : ℝ → E := fun t => (fderiv ℝ F (γ t) - M) (z - w)
  have hD (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt ((F - ⇑M) ∘ γ) (R t) t :=
    (((hF t ht).differentiableAt (by norm_num)).hasFDerivAt.sub
      M.hasFDerivAt).comp_hasDerivAt t (hγ t)
  have hR : ContinuousOn R (uIcc (0 : ℝ) 1) := fun t ht =>
    ((((hF t ht).continuousAt_fderiv (by norm_num)).comp (hγ t).continuousAt).sub
      continuousAt_const).clm_apply continuousAt_const |>.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hR.intervalIntegrable
  sub_eq_iff_eq_add'.mp (by
    simpa only [Function.comp_apply, Pi.sub_apply, γ, one_smul, add_sub_cancel, zero_smul,
      add_zero, sub_sub_sub_comm (F z) (M z), ← map_sub M] using h.symm)

/-- A uniform derivative bound controls the integrated remainder on the
full segment, in the same norm and with the same constant. -/
theorem segment_error {c : ℝ} (hc : 0 ≤ c) (hf : ContDiffOn ℝ 2 F disk)
    (hd : ∀ z ∈ disk, ‖fderiv ℝ F z - M‖ ≤ c) {z w : ℝ × ℝ}
    (hz : z ∈ disk) (hw : w ∈ disk) :
    ‖F z - F w - M (z - w)‖ ≤ c * ‖z - w‖ :=
  have h (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖(fderiv ℝ F (w + t • (z - w)) - M) (z - w)‖ ≤ c * ‖z - w‖ :=
    (ContinuousLinearMap.opNorm_le_iff hc).mp
      (hd _ (segment_mem_disk hz hw (uIoc_subset_uIcc ht))) (z - w)
  calc
    ‖F z - F w - M (z - w)‖ =
        ‖∫ t : ℝ in 0..1, (fderiv ℝ F (w + t • (z - w)) - M) (z - w)‖ :=
      congrArg norm (sub_eq_iff_eq_add'.mpr (segment_identity hf hz hw))
    _ ≤ c * ‖z - w‖ := by
      simpa only [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const h

end GiantVortex.RightTail
end
