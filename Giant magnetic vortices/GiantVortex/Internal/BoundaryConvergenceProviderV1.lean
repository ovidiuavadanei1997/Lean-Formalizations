module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.IntervalH2Representatives
import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import GiantVortex.Frozen.FixedWindowQuantRateV1
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section WindowEnergy

open IntervalH2Analysis LeftlineInterfaceBackgroundJointContinuityV1

local notation "EnergyJet" => ℝ × (ℝ × ℝ) × (ℝ × ℝ)

-- Include the coupling in the compact set on which we bound the density.
private theorem ten_energy_background (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (M : ℝ) :
    ∃ B : ℝ, ∀ β ∈ J, ∀ y ∈ Icc (-M) M,
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      ‖((β : ℝ), (f y, g y), (deriv f y, deriv g y))‖ ≤ B := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hc : Continuous (fun z : J × ℝ =>
      let β := z.1.val
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      ((β : ℝ), (f z.2, g z.2), (deriv f z.2, deriv g z.2))) :=
    continuous_fst.subtype_val.subtype_val.prodMk
      (((scalar_joint_continuous J hJ.closure).prodMk
        (gauge_joint_continuous J hJ.closure)).prodMk
      ((scalar_velocity_joint_continuous J hJ.closure).prodMk
        (gauge_velocity_joint_continuous J hJ.closure)))
  obtain ⟨B, hB⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := (univ : Set J) ×ˢ Icc (-M) M))
  exact ⟨B, fun β hβ y hy => hB (⟨β, hβ⟩, y) ⟨mem_univ _, hy⟩⟩

private theorem ten_energy_lipschitz (B : ℝ) :
    let E := fun x : EnergyJet =>
      x.2.2.1 ^ 2 + (1/2 : ℝ) * x.2.2.2 ^ 2 + x.2.1.2 ^ 2 * x.2.1.1 ^ 2 +
        (x.1 / 2) * (1 - x.2.1.1 ^ 2) ^ 2
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → ‖E x - E y‖ ≤ L * ‖x - y‖ := by
  intro E
  have hc : ContDiff ℝ 1 E := by
    unfold E
    fun_prop
  obtain ⟨L, hL⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : EnergyJet) B) (isCompact_closedBall _ _)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro x y hx hy
  have hm := hL.dist_le_mul x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  simpa only [dist_eq_norm] using hm

-- Each of the two continuous representatives controls both coordinates.
private theorem ten_energy_pair {M : ℝ} (hm : -M < M)
    (V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M)
    (i : Fin 2) (u v : ℝ → ℝ)
    (he : V.val i.castSucc =ᵐ[volume.restrict (Icc (-M) M)]
      (fun y => WithLp.toLp 2 ![u y, v y])) :
    ∀ᵐ y ∂volume.restrict (Icc (-M) M),
      ‖(u y, v y)‖ ≤ traceConstant (-M) M * ‖V.val‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, he, represents_representative hm i V]
    with y hy hey hry
  have h : ‖WithLp.toLp 2 ![u y, v y]‖ ≤ traceConstant (-M) M * ‖V.val‖ := by
    rw [← hey]
    exact (congrArg norm (hry hy)).le.trans (norm_representative_apply_le hm i V ⟨y, hy⟩)
  exact (max_le (PiLp.norm_apply_le (WithLp.toLp 2 ![u y, v y]) 0)
    (PiLp.norm_apply_le (WithLp.toLp 2 ![u y, v y]) 1)).trans h

private theorem ten_energy_integrable {M : ℝ} (b : ℝ) (u v : ℝ → ℝ)
    (hu : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 u y)
    (hv : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 v y) :
    IntegrableOn (fun y => (deriv u y)^2 + (1/2 : ℝ) * (deriv v y)^2 + (v y)^2 * (u y)^2 +
      (b / 2) * (1 - (u y)^2)^2) (Icc (-M) M) := by
  have hdu : ContinuousOn (deriv u) (Icc (-M) M) := fun y hy =>
    ((hu y hy).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hdv : ContinuousOn (deriv v) (Icc (-M) M) := fun y hy =>
    ((hv y hy).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hcu : ContinuousOn u (Icc (-M) M) :=
    fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc (-M) M) :=
    fun y hy => (hv y hy).continuousAt.continuousWithinAt
  apply ContinuousOn.integrableOn_Icc
  fun_prop

private theorem ten_energy (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {M : ℝ} (hM : 0 < M) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ β ∈ J, ∀ R : ℝ, 1 ≤ R → ∀ Φ Γ : ℝ → ℝ,
      (∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Φ y) →
      (∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Γ y) →
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      ∀ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
        V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
          (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) →
        V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
          (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) →
        ‖V.val‖ ≤ C / R →
        let e := fun (u v : ℝ → ℝ) y =>
          (deriv u y)^2 + (1/2 : ℝ) * (deriv v y)^2 + (v y)^2 * (u y)^2 +
            ((β : ℝ)/2) * (1-(u y)^2)^2
        IntegrableOn (e Φ Γ) (Icc (-M) M) ∧ IntegrableOn (e f g) (Icc (-M) M) ∧
          |(∫ y in Icc (-M) M, e Φ Γ y) - (∫ y in Icc (-M) M, e f g y)| ≤ D / R := by
  have hm : -M < M := (neg_neg_of_pos hM).trans hM
  let T := traceConstant (-M) M
  have hT : 0 ≤ T := traceConstant_nonneg hm
  obtain ⟨B, hB⟩ := ten_energy_background J hJ M
  obtain ⟨L, hL, hlip⟩ := ten_energy_lipschitz (T * C + B)
  have hTC := mul_nonneg hT hC.le
  refine ⟨L * (T * C) * (M - -M) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hL hTC) (sub_nonneg.mpr hm.le)) one_pos, ?_⟩
  intro β hβ R hR Φ Γ hΦ hΓ f g V he₀ he₁ hV e
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hi : IntegrableOn (e Φ Γ) (Icc (-M) M) :=
    ten_energy_integrable β Φ Γ hΦ hΓ
  have hj : IntegrableOn (e f g) (Icc (-M) M) :=
    ten_energy_integrable β f g (fun _ _ => hs.1.contDiffAt) (fun _ _ => hs.2.1.contDiffAt)
  refine ⟨hi, hj, ?_⟩
  have hp := ten_energy_pair hm V 0 (fun y => Φ y - f y) (fun y => Γ y - g y) he₀
  have hq := ten_energy_pair hm V 1 (fun y => deriv Φ y - deriv f y)
    (fun y => deriv Γ y - deriv g y) he₁
  have hbound : ∀ᵐ y ∂volume.restrict (Icc (-M) M),
      ‖e Φ Γ y - e f g y‖ ≤ L * (T * C / R) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hp, hq] with y hy h₀ h₁
    let x := ((β : ℝ), (Φ y, Γ y), (deriv Φ y, deriv Γ y))
    let z := ((β : ℝ), (f y, g y), (deriv f y, deriv g y))
    have hz : ‖z‖ ≤ B := hB β hβ y hy
    have hd : ‖x - z‖ ≤ T * C / R := by
      calc
        ‖x - z‖ ≤ T * ‖V.val‖ := by
          refine max_le (show ‖(β : ℝ) - β‖ ≤ T * ‖V.val‖ from ?_) (max_le h₀ h₁)
          rw [sub_self, norm_zero]
          exact mul_nonneg hT (norm_nonneg _)
        _ ≤ T * C / R := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hV hT
    have hx : ‖x‖ ≤ T * C + B :=
      (norm_le_norm_sub_add x z).trans (add_le_add (hd.trans (div_le_self hTC hR)) hz)
    exact (hlip x z hx (hz.trans (le_add_of_nonneg_left hTC))).trans
      (mul_le_mul_of_nonneg_left hd hL)
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae measure_Icc_lt_top hbound).trans ?_
  rw [Real.volume_real_Icc_of_le hm.le, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hR)

end WindowEnergy
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

private theorem ten_singleton (F G : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn F (Icc (-(0:ℝ)) 0) ∧ IntegrableOn G (Icc (-(0:ℝ)) 0) ∧
      |(∫ y in Icc (-(0:ℝ)) 0, F y) - (∫ y in Icc (-(0:ℝ)) 0, G y)| ≤ a := by
  have he : volume.restrict (Icc (-(0:ℝ)) 0) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  simp only [IntegrableOn,he,integrable_zero_measure,integral_zero_measure,sub_zero,abs_zero,
    ha,and_self]

/-- Enlarge the common threshold so every translated point is in the
classical region, including the two endpoints. -/
private theorem ten_classical (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let Φ := fun y => U.1 (R + y)
      let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
      1 ≤ R ∧ (∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Φ y) ∧
        ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Γ y := by
  obtain ⟨b,hb,hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) J) (fun β _ => β.property.1)
  obtain ⟨N,hN,hr⟩ := RadialCore.exists_uniform_radius_ge b hb (M+1) (by positivity)
  refine ⟨N,hN,?_⟩
  intro β hβ n hn U hU hmin R Φ Γ
  have h := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).mpr rfl
  have hl := hr n hn β (hbJ β hβ) β.property.2.le U hU hmin R h.1 h.2
  have hpos : ∀ y ∈ Icc (-M) M, 0 < R + y := fun y hy => by linarith only [hl,hy.1]
  obtain ⟨hφ,ha,_⟩ := RadialVariation.classical_equations_of_minimum
    (le_trans (by decide : 1 ≤ 2) (hN.trans hn)) hU hmin
  exact ⟨(le_add_of_nonneg_left hM).trans hl,
    fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy),
    fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy)⟩

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem boundary_convergence_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            ∃ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
              V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
              V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
              ‖V.val‖ ≤ C / R
                ∧ let e := fun (u v : ℝ → ℝ) y =>
                    (deriv u y)^2 + (1/2 : ℝ) * (deriv v y)^2 + (v y)^2 * (u y)^2 +
                      ((β : ℝ)/2) * (1-(u y)^2)^2
                  IntegrableOn (e Φ Γ) (Icc (-M) M) ∧ IntegrableOn (e f g) (Icc (-M) M) ∧
                  |(∫ y in Icc (-M) M, e Φ Γ y) - (∫ y in Icc (-M) M, e f g y)| ≤ C / R :=
by
  intro J hJ ho M hM
  obtain ⟨C,hC,N,hN,hgraph⟩ := fixed_window_quant_rate J hJ ho M hM
  rcases hM.eq_or_lt with hzero | hm
  · subst M
    refine ⟨C,hC,N,hN,?_⟩
    intro β hβ n hn U hU hmin R Φ Γ f g
    obtain ⟨V,h₀,h₁,hv⟩ := hgraph β hβ n hn U hU hmin
    have hr := ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).mpr rfl).1
    exact ⟨V,h₀,h₁,hv,ten_singleton _ _ (div_nonneg hC.le hr.le)⟩
  obtain ⟨D,hD,henergy⟩ := ten_energy J hJ hm hC
  obtain ⟨L,_,hclass⟩ := ten_classical J hJ hm.le
  refine ⟨C+D,add_pos hC hD,max N L,hN.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  obtain ⟨V,h₀,h₁,hv⟩ := hgraph β hβ n hn₀ U hU hmin
  obtain ⟨hr,hΦ,hΓ⟩ := hclass β hβ n hn₁ U hU hmin
  obtain ⟨hi,hj,he⟩ := henergy β hβ R hr Φ Γ hΦ hΓ V h₀ h₁ hv
  have hr' : 0 ≤ R := zero_le_one.trans hr
  exact ⟨V,h₀,h₁,hv.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD.le) hr'),
    hi,hj,he.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC.le) hr')⟩

end GiantVortex.Internal
end
