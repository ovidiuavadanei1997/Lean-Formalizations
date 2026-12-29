module

public import GiantVortex.RightComparisonNorm
import GiantVortex.SaturatingBesselParameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Evaluation of the two-amplitude comparison at the cutoff. The constant
term in the first physical coordinate cancels in the difference. -/

public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {R : ℝ}

private theorem endpoint_fields_le (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    {u : ExteriorC2Space β K} {C : ℝ} (hu : wNorm R u ≤ C) (j : Fin 3) :
    let x : Ici (K : ℝ) := ⟨K, le_rfl⟩
    ‖fieldG u j x‖ ≤ C / (R + (K : ℝ)) ∧ ‖-fieldH u j x‖ ≤ C / (R + (K : ℝ)) :=
  let x : Ici (K : ℝ) := ⟨K, le_rfl⟩
  have hw : weight R K x = 1 / (R + (K : ℝ)) :=
    (RadialExterior.saturating_weight_at_cutoff hK hR).1
  have hd := add_pos (zero_lt_one.trans_le hR) K.property
  have hs : sizeAt u j x ≤ C / (R + (K : ℝ)) :=
    calc
      _ ≤ wNorm R u * weight R K x := sizeAt_le hK hR u j x
      _ = wNorm R u / (R + (K : ℝ)) := by rw [hw, ← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right hu hd.le
  have he (p : ℝ) : 1 ≤ Real.exp (Real.sqrt p * (x : ℝ)) :=
    Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) K.property.le)
  have hg : |fieldG u j x| ≤ sizeAt u j x :=
    (le_mul_of_one_le_left (abs_nonneg _) (he 2)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  have hh : |fieldH u j x| ≤ sizeAt u j x :=
    (le_mul_of_one_le_left (abs_nonneg _) (he (2 * (β : ℝ)))).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  ⟨(Real.norm_eq_abs _).trans_le (hg.trans hs),
    (norm_neg _).trans_le ((Real.norm_eq_abs _).trans_le (hh.trans hs))⟩

private theorem exists_endpoint_map (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (β : Ioo (0 : ℝ) 4) :
    ∃ L : ExteriorC2Space β K →L[ℝ] (Fin 4 → ℝ),
      (∀ u v, cauchyTrace u - cauchyTrace v = L (u - v)) ∧
      ∀ u C, wNorm R u ≤ C → ‖L u‖ ≤ C / (R + (K : ℝ)) :=
  let x : Ici (K : ℝ) := ⟨K, le_rfl⟩
  let w := expWeight K (Real.sqrt 2)
  let v := expWeight K (Real.sqrt (2 * (β : ℝ)))
  let I := (jetSubmodule K w v).subtypeL
  let G (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    w x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectG K j).comp I))
  let H (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    v x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectH K j).comp I))
  let L : ExteriorC2Space β K →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi (φ := fun _ : Fin 4 => ℝ) ![-H 0, G 0, -H 1, G 1]
  have hf (u t : ExteriorC2Space β K) :
      cauchyTrace u - cauchyTrace t = L (u - t) :=
    have he : cauchyTrace u - cauchyTrace t = L u - L t := by
      funext i
      fin_cases i
      · exact (sub_sub_sub_cancel_left (fieldH u 0 x) (fieldH t 0 x) 1).trans
          (neg_sub_neg _ _).symm
      · rfl
      · rfl
      · rfl
    he.trans (map_sub L u t).symm
  have hb (u : ExteriorC2Space β K) (C : ℝ) (hu : wNorm R u ≤ C) :
      ‖L u‖ ≤ C / (R + (K : ℝ)) :=
    (pi_norm_le_iff_of_nonempty _).mpr fun i => by
      fin_cases i
      · exact (endpoint_fields_le hK hR hu 0).2
      · exact (endpoint_fields_le hK hR hu 0).1
      · exact (endpoint_fields_le hK hR hu 1).2
      · exact (endpoint_fields_le hK hR hu 1).1
  ⟨L, hf, hb⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem endpoint_d1_sub (L : E →L[ℝ] F) {U V : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hU : DifferentiableAt ℝ U z) (hV : DifferentiableAt ℝ V z) (h : ℝ × ℝ) :
    d1 (fun t => L (U t - V t)) z h = L (d1 U z h - d1 V z h) :=
  congrArg (fun M : (ℝ × ℝ) →L[ℝ] F => M h)
    (L.hasFDerivAt.comp z (hU.hasFDerivAt.sub hV.hasFDerivAt)).fderiv

private theorem endpoint_differentiable_d1 {U : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U z) (h : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t => d1 U t h) z :=
  ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const h)

private theorem endpoint_d2_sub (L : E →L[ℝ] F) {U V : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U z) (hV : ContDiffAt ℝ 2 V z) (h k : ℝ × ℝ) :
    d2 (fun t => L (U t - V t)) z h k = L (d2 U z h k - d2 V z h k) :=
  have he : (fun t => d1 (fun x => L (U x - V x)) t h) =ᶠ[𝓝 z]
      (fun t => L (d1 U t h - d1 V t h)) :=
    ((hU.eventually (by norm_num)).and (hV.eventually (by norm_num))).mono fun _ ht =>
      endpoint_d1_sub L (ht.1.differentiableAt (by norm_num))
        (ht.2.differentiableAt (by norm_num)) h
  (congrArg (fun M : (ℝ × ℝ) →L[ℝ] F => M k) (he.fderiv_eq (𝕜 := ℝ))).trans
    (endpoint_d1_sub L (endpoint_differentiable_d1 hU h) (endpoint_differentiable_d1 hV h) k)

/-- Uniform estimates for the difference and each of its first and second
amplitude derivatives pass to the four Cauchy coordinates at the same rate. -/
theorem trace_comparison (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    {U V : ℝ × ℝ → ExteriorC2Space β K}
    (hU : ContDiffOn ℝ 2 U disk) (hV : ContDiffOn ℝ 2 V disk)
    {z : ℝ × ℝ} (hz : z ∈ disk) {C : ℝ}
    (h0 : wNorm R (U z - V z) ≤ C)
    (h1 : ∀ h, ‖h‖ ≤ 1 → wNorm R (d1 U z h - d1 V z h) ≤ C)
    (h2 : ∀ h k, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → wNorm R (d2 U z h k - d2 V z h k) ≤ C) :
    let T := fun x => cauchyTrace (U x) - cauchyTrace (V x)
    C / (R + (K : ℝ)) ≤ C / R ∧ ‖T z‖ ≤ C / (R + (K : ℝ)) ∧
      (∀ h, ‖h‖ ≤ 1 → ‖d1 T z h‖ ≤ C / (R + (K : ℝ))) ∧
      (∀ h k, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → ‖d2 T z h k‖ ≤ C / (R + (K : ℝ))) :=
  let T := fun x => cauchyTrace (U x) - cauchyTrace (V x)
  have ho : IsOpen disk :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hu := hU.contDiffAt (ho.mem_nhds hz)
  have hv := hV.contDiffAt (ho.mem_nhds hz)
  have hC := (wNorm_nonneg hK hR _).trans h0
  (exists_endpoint_map hK hR β).elim fun L ⟨hl, hb⟩ =>
    have he : T = fun t => L (U t - V t) := funext fun t => hl (U t) (V t)
    have hd (h : ℝ × ℝ) : d1 T z h = L (d1 U z h - d1 V z h) :=
      (congrArg (fun f => d1 f z h) he).trans (endpoint_d1_sub L
        (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) h)
    have hdd (h k : ℝ × ℝ) : d2 T z h k = L (d2 U z h k - d2 V z h k) :=
      (congrArg (fun f => d2 f z h k) he).trans (endpoint_d2_sub L hu hv h k)
    ⟨div_le_div_of_nonneg_left hC (zero_lt_one.trans_le hR) (le_add_of_nonneg_right K.property.le),
      (congrArg norm (hl (U z) (V z))).trans_le (hb _ _ h0),
      fun h hh => (congrArg norm (hd h)).trans_le (hb _ _ (h1 h hh)),
      fun h k hh hk => (congrArg norm (hdd h k)).trans_le (hb _ _ (h2 h k hh hk))⟩

end GiantVortex.RightTail
end
