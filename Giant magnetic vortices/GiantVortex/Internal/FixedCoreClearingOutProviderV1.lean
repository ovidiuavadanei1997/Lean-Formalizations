module

public import GiantVortex.RadialUniformClosedCoreScalar
public import GiantVortex.RadialUniformClosedCoreMagnetic

/-! The two separately proved closed-core supremum bounds, with one common
choice of constants before the sublinear exponent and all minimizer data. -/

public section
open Set
namespace GiantVortex.Internal

theorem fixed_core_clearing_out_v1 :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        U.1 0 = 0 → U.2 0 = 1 →
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ M ∈ Icc L₀ (R ^ (α : ℝ)),
          sSup (U.1 '' Icc 0 (R - M)) +
              sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) ∧
          sSup ((fun r => |q r|) '' Icc 0 (R - M)) +
              R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) := by
  intro J hJ hJo
  obtain ⟨Ls,hLs,cs,hcs,Cs,hCs,hs⟩ := RadialCore.uniform_closed_core_scalar_bound J hJ
  obtain ⟨Lm,hLm,cm,hcm,Cm,hCm,hm⟩ := RadialCore.uniform_closed_core_magnetic_bound J hJ hJo
  let L : ℝ := max Ls Lm
  let c : ℝ := min cs cm
  let C : ℝ := Cs + Cm
  refine ⟨L,hLs.trans_le (le_max_left _ _),c,lt_min hcs hcm,C,add_pos hCs hCm,?_⟩
  intro α
  obtain ⟨Ns,hNs,hscalar⟩ := hs α
  obtain ⟨Nm,hNm,hmagnetic⟩ := hm α
  refine ⟨max Ns Nm,hNs.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin hφ0 ha0
  have hns : Ns ≤ n := (le_max_left _ _).trans hn
  have hnm : Nm ≤ n := (le_max_right _ _).trans hn
  let R := radialMagneticRadius (hNs.trans hns) β.property hU hmin
  let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
  change ∀ M ∈ Icc L (R ^ (α : ℝ)),
    sSup (U.1 '' Icc 0 (R - M)) +
      sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) '' Icc 0 (R - M)) ≤
      C * Real.exp (-c * M ^ 2) ∧
    sSup ((fun r => |q r|) '' Icc 0 (R - M)) +
      R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤
      C * Real.exp (-c * M ^ 2)
  intro M hM
  have hMs : M ∈ Icc Ls (R ^ (α : ℝ)) := ⟨(le_max_left _ _).trans hM.1,hM.2⟩
  have hMm : M ∈ Icc Lm (R ^ (α : ℝ)) := ⟨(le_max_right _ _).trans hM.1,hM.2⟩
  have hscalarM := hscalar β hβ n hns U hU hmin hφ0 M hMs
  have hmagneticM := hmagnetic β hβ n hnm U hU hmin ha0 M hMm
  have hes : Real.exp (-cs * M ^ 2) ≤ Real.exp (-c * M ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg M)
  have hem : Real.exp (-cm * M ^ 2) ≤ Real.exp (-c * M ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg M)
  constructor
  · exact hscalarM.trans ((mul_le_mul_of_nonneg_left hes hCs.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCm.le) (Real.exp_pos _).le))
  · exact hmagneticM.trans ((mul_le_mul_of_nonneg_left hem hCm.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs.le) (Real.exp_pos _).le))

end GiantVortex.Internal
end
