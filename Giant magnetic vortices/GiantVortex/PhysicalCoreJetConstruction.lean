module

public import GiantVortex.IntervalJetCalculus
public import GiantVortex.RadialMinimizerRegularity

/-! Genuine finite interval jets of the actual reflected scalar and magnetic
discrepancy. Their velocity coordinates are the derivatives of those same
physical functions, obtained from the full minimizer's interior regularity. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem physical_core_contDiffAt {n : ℕ} {β R x : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hx : x < R) :
    ContDiffAt ℝ 2 (fun η => U.1 (R - η)) x ∧
    ContDiffAt ℝ 2 (fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
      ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)) x := by
  obtain ⟨hφ, ha, _heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have href : ContDiffAt ℝ 2 (fun η : ℝ => R - η) x :=
    contDiffAt_const.sub contDiffAt_id
  have hφr := (hφ.contDiffAt (Ioi_mem_nhds (sub_pos.mpr hx))).comp x href
  have har := (ha.contDiffAt (Ioi_mem_nhds (sub_pos.mpr hx))).comp x href
  have hdiv : ContDiffAt ℝ 2 (fun η : ℝ => (n : ℝ) / (R - η)) x :=
    contDiffAt_const.div href (sub_pos.mpr hx).ne'
  exact ⟨hφr, (hdiv.mul har).sub (hdiv.sub ((contDiffAt_const.mul href).div_const _))⟩

theorem exists_physical_core_jets {n : ℕ} {β R K T : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hTR : T < R) :
    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
    let H : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
      ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)
    ∃ Z : IntervalC1.Jet K T × IntervalC1.Jet K T,
      ∀ x : Icc K T,
        IntervalC1.value Z.1 x = Φ x ∧ IntervalC1.velocity Z.1 x = deriv Φ x ∧
        IntervalC1.value Z.2 x = H x ∧ IntervalC1.velocity Z.2 x = deriv H x := by
  intro Φ H
  have hreg (x : ℝ) (hx : x ∈ Icc K T) :
      ContDiffAt ℝ 2 Φ x ∧ ContDiffAt ℝ 2 H x :=
    physical_core_contDiffAt hn hU hmin (hx.2.trans_lt hTR)
  have hφc : ContinuousOn Φ (Icc K T) :=
    fun x hx => (hreg x hx).1.continuousAt.continuousWithinAt
  have hHc : ContinuousOn H (Icc K T) :=
    fun x hx => (hreg x hx).2.continuousAt.continuousWithinAt
  have hφd : ∀ x ∈ Icc K T, ContDiffAt ℝ 1 (deriv Φ) x :=
    fun x hx => (hreg x hx).1.derivWithin (by norm_num)
  have hHd : ∀ x ∈ Icc K T, ContDiffAt ℝ 1 (deriv H) x :=
    fun x hx => (hreg x hx).2.derivWithin (by norm_num)
  refine ⟨(IntervalC1.ofFunctions Φ (deriv Φ) hφc
    (fun x hx => (hφd x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((hreg x hx).1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt),
    IntervalC1.ofFunctions H (deriv H) hHc
    (fun x hx => (hHd x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((hreg x hx).2.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)), ?_⟩
  exact fun _ => ⟨rfl, rfl, rfl, rfl⟩

end GiantVortex.RadialCore
end
