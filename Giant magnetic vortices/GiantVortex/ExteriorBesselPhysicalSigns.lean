module

public import GiantVortex.RadialMinimizerRegularity
public import GiantVortex.RadialScalarCapBound
public import GiantVortex.RadialMaximumPrinciple
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Strict physical signs from the actual radial equations and endpoint data. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

/-- Finite linear-ODE uniqueness, with zero data at the right endpoint. -/
private theorem linear_zero_of_terminal_zero {a b : ℝ}
    {A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {u : ℝ → ℝ × ℝ}
    (hA : ContinuousOn A (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t)
    (hb : u b = 0) : ∀ t ∈ Icc a b, u t = 0 := by
  let Ac : C(Icc a b, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ⟨fun t => A (t : ℝ), continuousOn_iff_continuous_domRestrict.mp hA⟩
  let K : NNReal := ‖Ac‖₊
  have hL : ∀ t ∈ Ioc a b, LipschitzOnWith K (A t) (univ : Set (ℝ × ℝ)) := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := A t) (K := K) (Ac.norm_coe_le_norm ⟨t, ht.1.le, ht.2⟩)).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => (univ : Set (ℝ × ℝ)))
    hL (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : ℝ × ℝ)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hb

/-- A scalar linear equation with zero position and velocity at the terminal
point vanishes throughout the finite interval. -/
private theorem scalar_zero_of_terminal_zero {a b : ℝ} {p q f fp : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (fp t) t)
    (hfp : ∀ t ∈ Icc a b, HasDerivAt fp (p t * fp t + q t * f t) t)
    (hfb : f b = 0) (hfpb : fp b = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((p t) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (q t) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA : ContinuousOn A (Icc a b) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk
        ((hp.smul continuousOn_const).add (hq.smul continuousOn_const)))
  have hstate : ∀ t ∈ Icc a b,
      HasDerivAt (fun x => (f x, fp x)) (A t (f t, fp t)) t := by
    intro t ht
    exact (hf t ht).prodMk (hfp t ht)
  have hzero := linear_zero_of_terminal_zero hA hstate
    (show (f b, fp b) = (0 : ℝ × ℝ) from Prod.ext hfb hfpb)
  intro t ht
  exact congrArg Prod.fst (hzero t ht)

/-- A nonnegative actual magnetic minimizer cannot reach zero at any positive
radius: zero Cauchy data would contradict its origin limit one. -/
theorem magnetic_positive_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {u : ℝ} (hu : 0 < u) : 0 < U.2 u := by
  obtain ⟨_, ha, hODE⟩ :=
    RadialVariation.classical_equations_of_minimum ((by decide : 1 ≤ 2).trans hn) hU hmin
  by_contra hpos
  have hzero : U.2 u = 0 :=
    le_antisymm (le_of_not_gt hpos) ((hU.2.2.2.1 u hu).2)
  have hlocal : IsLocalMin U.2 u := by
    filter_upwards [Ioi_mem_nhds hu] with r hr
    simpa only [hzero] using (hU.2.2.2.1 r hr).2
  have hderzero : deriv U.2 u = 0 := hlocal.deriv_eq_zero
  have horigin : Tendsto U.2 (𝓝[>] (0 : ℝ)) (𝓝 1) := hU.2.2.2.2.2.1
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < U.2 r :=
    horigin.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) u := Ioo_mem_nhdsGT hu
  obtain ⟨v, hv, hav⟩ := (hsmall.and hnear).exists
  have hsub : Icc v u ⊆ Ioi (0 : ℝ) := fun r hr => hv.1.trans_le hr.1
  have hp : ContinuousOn (fun r : ℝ => r⁻¹) (Icc v u) :=
    continuousOn_id.inv₀ (fun r hr => (hsub hr).ne')
  have hq : ContinuousOn (fun r : ℝ => 2 * U.1 r ^ 2) (Icc v u) :=
    continuousOn_const.mul ((hU.1.mono hsub).pow 2)
  have hf : ∀ r ∈ Icc v u, HasDerivAt U.2 (deriv U.2 r) r := by
    intro r hr
    exact ((ha.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hr))).hasDerivAt
  have hfp : ∀ r ∈ Icc v u, HasDerivAt (deriv U.2)
      (r⁻¹ * deriv U.2 r + (2 * U.1 r ^ 2) * U.2 r) r := by
    intro r hr
    have hda : ContDiffOn ℝ 1 (deriv U.2) (Ioi (0 : ℝ)) :=
      ha.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd := (hda.differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hr))).hasDerivAt
    apply hd.congr_deriv
    nlinarith only [(hODE r (hsub hr)).2]
  have hz : U.2 v = 0 :=
    scalar_zero_of_terminal_zero hp hq hf hfp hzero hderzero v ⟨le_rfl, hv.2.le⟩
  exact hav.ne' hz

/-- A scalar minimizer cannot equal one at a positive point: its equation
would have positive second derivative at that local maximum. -/
theorem scalar_defect_positive_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {u : ℝ} (hu : 0 < u) : 0 < 1 - U.1 u := by
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hamag := magnetic_positive_of_minimum hn hU hmin hu
  obtain ⟨_, _, hODE⟩ :=
    RadialVariation.classical_equations_of_minimum ((by decide : 1 ≤ 2).trans hn) hU hmin
  by_contra hpos
  have hphi : U.1 u = 1 :=
    le_antisymm (hcap u hu) (by linarith only [le_of_not_gt hpos])
  have hlocal : IsLocalMax U.1 u := by
    filter_upwards [Ioi_mem_nhds hu] with r hr
    simpa only [hphi] using hcap r hr
  have hdd := RadialOrigin.second_deriv_nonpos_of_localMax hlocal
    (hU.1.continuousAt (isOpen_Ioi.mem_nhds hu))
  have heq : deriv (deriv U.1) u = (n : ℝ) ^ 2 / u ^ 2 * U.2 u ^ 2 := by
    simpa only [hphi, hlocal.deriv_eq_zero, one_pow, mul_zero, mul_one,
      sub_self, add_zero] using (hODE u hu).1
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast ((by decide : 0 < 2).trans_le hn)
  have hpositive : 0 < (n : ℝ) ^ 2 / u ^ 2 * U.2 u ^ 2 :=
    mul_pos (div_pos (sq_pos_of_pos hnpos) (sq_pos_of_pos hu)) (sq_pos_of_pos hamag)
  exact hpositive.not_ge (heq ▸ hdd)

/-- The actual strict magnetic and defect signs, retaining the canonical weak
profile bounds, require only full radial minimality and the source parameters. -/
theorem physical_values_strict_signs {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {u : ℝ} (hu : 0 < u) :
    0 < U.2 u ∧ 0 < 1 - U.1 u ∧ 0 ≤ U.1 u ∧ U.1 u ≤ 1 ∧ 0 ≤ U.2 u := by
  exact ⟨magnetic_positive_of_minimum hn hU hmin hu,
    scalar_defect_positive_of_minimum hn hβ hU hmin hu,
    (hU.2.2.2.1 u hu).1, RadialCap.scalar_le_one_of_minimum hβ hU hmin u hu,
    (hU.2.2.2.1 u hu).2⟩

end GiantVortex.RadialExterior
end
