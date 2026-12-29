module

public import GiantVortex.PairedHalfLineC2Complete
public import GiantVortex.PairedHalfLineC2Norm
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import GiantVortex.HalfLineJetDerivativeIdentification
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Realization and uniqueness of paired weighted second jets. Derivatives
are genuine within derivatives on the closed ray, including its endpoint. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction ContDiff
namespace GiantVortex.PairedHalfLineC2

/-- Realize two actual derivative families under paired bounds at each order. -/
theorem exists_jet_of_bounds {a : ℝ} {wG wH : C(Ici a, ℝ)}
    {G H : Fin 3 → ℝ → ℝ} (B : Fin 3 → ℝ)
    (hwG : ∀ x, wG x ≠ 0) (hwH : ∀ x, wH x ≠ 0) (hB : ∀ j, 0 ≤ B j)
    (hcG : ∀ j, ContinuousOn (G j) (Ici a))
    (hcH : ∀ j, ContinuousOn (H j) (Ici a))
    (hdG : ∀ (j : Fin 2) x, x ∈ Ici a →
      HasDerivWithinAt (G j.castSucc) (G j.succ x) (Ici a) x)
    (hdH : ∀ (j : Fin 2) x, x ∈ Ici a →
      HasDerivWithinAt (H j.castSucc) (H j.succ x) (Ici a) x)
    (hb : ∀ (j : Fin 3) (x : Ici a), |G j x / wG x| + |H j x / wH x| ≤ B j) :
    ∃ z : Jet a wG wH,
      (∀ j x, fieldG z j x = G j x ∧ fieldH z j x = H j x) ∧
      ‖z‖ ≤ ∑ j : Fin 3, B j := by
  let q : Ambient a := WithLp.toLp 1 (fun j : Fin 3 =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici a => WithLp.toLp 1 (G j x / wG x, H j x / wH x))
      ((WithLp.prod_continuous_toLp 1 ℝ ℝ).comp
        (((hcG j).domRestrict.div wG.continuous hwG).prodMk
          ((hcH j).domRestrict.div wH.continuous hwH)))
      (B j) (fun x => by
        simpa only [WithLp.prod_norm_eq_of_L1, WithLp.fst, WithLp.snd, WithLp.ofLp_toLp,
          Real.norm_eq_abs] using hb j x))
  have hq : ∀ (j : Fin 3) (x : Ici a),
      wG x * (q j x).fst = G j x ∧ wH x * (q j x).snd = H j x :=
    fun j x => ⟨mul_div_cancel₀ (G j x) (hwG x), mul_div_cancel₀ (H j x) (hwH x)⟩
  have hmem : q ∈ jetSubmodule a wG wH := mem_jetSubmodule.mpr
    ⟨fun j => ⟨G j.castSucc, fun x => (hq j.castSucc x).1.symm,
      fun x => (hdG j x x.property).congr_deriv (hq j.succ x).1.symm⟩,
      fun j => ⟨H j.castSucc, fun x => (hq j.castSucc x).2.symm,
        fun x => (hdH j x x.property).congr_deriv (hq j.succ x).2.symm⟩⟩
  exact ⟨⟨q, hmem⟩, hq, norm_le_of_pair_bounds ⟨q, hmem⟩ B hB hb⟩

/-- Nonvanishing weights make all physical derivative coordinates faithful. -/
theorem ext {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (hwG : ∀ x, wG x ≠ 0) (hwH : ∀ x, wH x ≠ 0) {z u : Jet a wG wH}
    (hG : ∀ j x, fieldG z j x = fieldG u j x)
    (hH : ∀ j x, fieldH z j x = fieldH u j x) : z = u := by
  exact Subtype.ext (PiLp.ext (fun j => BoundedContinuousFunction.ext (fun x =>
    (WithLp.ext_iff 1).mpr (Prod.ext
      ((mul_left_cancel₀ (hwG x)) (hG j x))
      ((mul_left_cancel₀ (hwH x)) (hH j x))))))

/-- Identify an adjacent first-component jet with any genuine representative. -/
theorem fieldG_succ_eq_of_hasDerivWithinAt {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 2) {f fp : ℝ → ℝ}
    (hv : ∀ x : Ici a, fieldG z j.castSucc x = f x)
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt f (fp x) (Ici a) x) :
    ∀ x : Ici a, fieldG z j.succ x = fp x := by
  exact HalfLineC1.velocity_eq_of_value
    (⟨adjacentG a j z.val, (mem_jetSubmodule.mp z.property).1 j⟩ : HalfLineC1.Jet a wG wG)
    hv hd

/-- Identify an adjacent second-component jet with any genuine representative. -/
theorem fieldH_succ_eq_of_hasDerivWithinAt {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 2) {f fp : ℝ → ℝ}
    (hv : ∀ x : Ici a, fieldH z j.castSucc x = f x)
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt f (fp x) (Ici a) x) :
    ∀ x : Ici a, fieldH z j.succ x = fp x := by
  exact HalfLineC1.velocity_eq_of_value
    (⟨adjacentH a j z.val, (mem_jetSubmodule.mp z.property).2 j⟩ : HalfLineC1.Jet a wH wH)
    hv hd

theorem fieldG_succ_eq_of_eq {a : ℝ} {wG wH : C(Ici a, ℝ)}
    {z u : Jet a wG wH} (j : Fin 2) (h : fieldG z j.castSucc = fieldG u j.castSucc) :
    fieldG z j.succ = fieldG u j.succ := by
  exact ContinuousMap.ext (fun x =>
    (((hasDerivWithinAt_fieldG z j x).congr_of_mem
      (fun t _ => congrArg (fun f : C(Ici a, ℝ) => HalfLineC1.extend f t) h.symm) x.property).derivWithin
      (uniqueDiffOn_Ici a x x.property)).symm.trans
        ((hasDerivWithinAt_fieldG u j x).derivWithin (uniqueDiffOn_Ici a x x.property)))

theorem fieldH_succ_eq_of_eq {a : ℝ} {wG wH : C(Ici a, ℝ)}
    {z u : Jet a wG wH} (j : Fin 2) (h : fieldH z j.castSucc = fieldH u j.castSucc) :
    fieldH z j.succ = fieldH u j.succ := by
  exact ContinuousMap.ext (fun x =>
    (((hasDerivWithinAt_fieldH z j x).congr_of_mem
      (fun t _ => congrArg (fun f : C(Ici a, ℝ) => HalfLineC1.extend f t) h.symm) x.property).derivWithin
      (uniqueDiffOn_Ici a x x.property)).symm.trans
        ((hasDerivWithinAt_fieldH u j x).derivWithin (uniqueDiffOn_Ici a x x.property)))

/-- The two physical values uniquely determine every jet when weights do not vanish. -/
theorem ext_value {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (hwG : ∀ x, wG x ≠ 0) (hwH : ∀ x, wH x ≠ 0) {z u : Jet a wG wH}
    (hG : fieldG z 0 = fieldG u 0) (hH : fieldH z 0 = fieldH u 0) : z = u := by
  have hG1 := fieldG_succ_eq_of_eq (z := z) (u := u) 0 hG
  have hG2 := fieldG_succ_eq_of_eq (z := z) (u := u) 1 hG1
  have hH1 := fieldH_succ_eq_of_eq (z := z) (u := u) 0 hH
  have hH2 := fieldH_succ_eq_of_eq (z := z) (u := u) 1 hH1
  apply ext hwG hwH
  · intro j x
    fin_cases j
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hG
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hG1
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hG2
  · intro j x
    fin_cases j
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hH
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hH1
    · exact congrArg (fun f : C(Ici a, ℝ) => f x) hH2

private theorem contDiffOn_two_of_derivative_chain {a : ℝ} {f g h : ℝ → ℝ}
    (hfg : ∀ x ∈ Ici a, HasDerivWithinAt f (g x) (Ici a) x)
    (hgh : ∀ x ∈ Ici a, HasDerivWithinAt g (h x) (Ici a) x)
    (hh : ContinuousOn h (Ici a)) : ContDiffOn ℝ 2 f (Ici a) := by
  have hg : ContDiffOn ℝ 1 g (Ici a) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mpr
      ⟨fun x hx => (hgh x hx).differentiableWithinAt,
        hh.congr (fun x hx => (hgh x hx).derivWithin (uniqueDiffOn_Ici a x hx))⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici a)]
  exact ⟨fun x hx => (hfg x hx).differentiableWithinAt, by norm_num,
    hg.congr (fun x hx => (hfg x hx).derivWithin (uniqueDiffOn_Ici a x hx))⟩

/-- The first value representative is genuinely C² on the closed ray. -/
theorem contDiffOn_fieldG {a : ℝ} {wG wH : C(Ici a, ℝ)} (z : Jet a wG wH) :
    ContDiffOn ℝ 2 (HalfLineC1.extend (fieldG z 0)) (Ici a) := by
  exact contDiffOn_two_of_derivative_chain
    (fun x hx => (hasDerivWithinAt_fieldG z 0 ⟨x, hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldG z 1) ⟨x, hx⟩).symm)
    (fun x hx => (hasDerivWithinAt_fieldG z 1 ⟨x, hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldG z 2) ⟨x, hx⟩).symm)
    (HalfLineC1.extend (fieldG z 2)).continuous.continuousOn

/-- The second value representative is genuinely C² on the closed ray. -/
theorem contDiffOn_fieldH {a : ℝ} {wG wH : C(Ici a, ℝ)} (z : Jet a wG wH) :
    ContDiffOn ℝ 2 (HalfLineC1.extend (fieldH z 0)) (Ici a) := by
  exact contDiffOn_two_of_derivative_chain
    (fun x hx => (hasDerivWithinAt_fieldH z 0 ⟨x, hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldH z 1) ⟨x, hx⟩).symm)
    (fun x hx => (hasDerivWithinAt_fieldH z 1 ⟨x, hx⟩).congr_deriv
      (HalfLineC1.extend_coe (fieldH z 2) ⟨x, hx⟩).symm)
    (HalfLineC1.extend (fieldH z 2)).continuous.continuousOn

end GiantVortex.PairedHalfLineC2
end
