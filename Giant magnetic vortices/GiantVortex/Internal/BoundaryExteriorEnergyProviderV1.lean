module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.BoundaryConvergenceV1
import GiantVortex.IntervalH2Representatives
import GiantVortex.EuclideanPairCalculus
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Tactic.Positivity
import GiantVortex.Frozen.ExactReducedDensitiesV1
import GiantVortex.TruncatedBackgroundMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.UniformPlanarBaseEnvelopes
import GiantVortex.Frozen.CoreClearingOutV1
import GiantVortex.LogarithmicWindowGeometry
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import GiantVortex.AffineExponentialTail
import GiantVortex.RadialGaussianMoments
import Mathlib.MeasureTheory.Group.Integral
import GiantVortex.Frozen.LeftQuantTailPropagationV1
import GiantVortex.Frozen.RightQuantTailPropagationV1
import GiantVortex.RadialScalarCapBound

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section TwelveWindow
open IntervalH2Analysis

-- Identify the two classical coordinates at every point, including both endpoints.
private theorem twelve_window_pair {K : ℝ} (hk : -K < K)
    (V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-K) K) (i : Fin 2)
    (u v : ℝ → ℝ)
    (hu : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 1 u y)
    (hv : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 1 v y)
    (he : V.val i.castSucc =ᵐ[volume.restrict (Icc (-K) K)]
      (fun y => WithLp.toLp 2 ![u y, v y]))
    {D : ℝ} (hD : traceConstant (-K) K * ‖V.val‖ ≤ D) :
    ∀ y ∈ Icc (-K) K, |u y| ≤ D ∧ |v y| ≤ D := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun y => WithLp.toLp 2 ![u y, v y]
  have hc : ContinuousOn z (Icc (-K) K) := fun y hy =>
    (EuclideanPair.contDiffAt_pair (hu y hy) (hv y hy)).continuousAt.continuousWithinAt
  let w : C(Icc (-K) K, EuclideanSpace ℝ (Fin 2)) := ⟨fun x => z x, hc.domRestrict⟩
  have hw : w = representative hk i V :=
    (representative_iff hk i V w).mpr (he.mono fun _ h _ => h)
  intro y hy
  have h : ‖z y‖ ≤ D := by
    change ‖w ⟨y, hy⟩‖ ≤ D
    rw [hw]
    exact (norm_representative_apply_le hk i V ⟨y, hy⟩).trans hD
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(PiLp.norm_apply_le (z y) 0).trans h, (PiLp.norm_apply_le (z y) 1).trans h⟩

private theorem twelve_window (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (ho : OrdConnected J) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Φ := fun y => U.1 (R + y)
        let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let f := (interfaceOrbit β).1
        let g := (interfaceOrbit β).2
        1 ≤ R ∧ ∀ y ∈ Icc (-K) K,
          |Φ y - f y| ≤ B/R ∧ |Γ y - g y| ≤ B/R ∧
          |deriv Φ y - deriv f y| ≤ B/R ∧ |deriv Γ y - deriv g y| ≤ B/R := by
  have hk := neg_lt_self (zero_lt_one.trans_le hK)
  have hk₀ := zero_le_one.trans hK
  obtain ⟨C, hC, N, hN, hgraph⟩ := boundary_convergence J hJ ho K hk₀
  obtain ⟨b, hb, hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) J) (fun β _ => β.property.1)
  obtain ⟨L, _, hlarge⟩ :=
    RadialCore.exists_uniform_radius_ge b hb (K + 1) (add_nonneg hk₀ zero_le_one)
  let T := traceConstant (-K) K
  have hT : 0 ≤ T := traceConstant_nonneg hk
  refine ⟨T * C + 1, add_pos_of_nonneg_of_pos (mul_nonneg hT hC.le) one_pos,
    max N L, hN.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  have hr := (radialMagneticRadius_characterization (hN.trans hn₀) β.property.1 hU hmin R).mpr rfl
  have hKR := hlarge n hn₁ β (hbJ β hβ) β.property.2.le U hU hmin R hr.1 hr.2
  have hpos : ∀ y ∈ Icc (-K) K, 0 < R + y := fun y hy => by linarith only [hKR, hy.1]
  obtain ⟨hφ, ha, _⟩ := RadialVariation.classical_equations_of_minimum
    (le_trans (by decide : 1 ≤ 2) (hN.trans hn₀)) hU hmin
  have hΦ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Φ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy)
  have hΓ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Γ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy)
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hf : ContDiff ℝ 2 f := hs.1
  have hg : ContDiff ℝ 2 g := hs.2.1
  obtain ⟨V, he₀, he₁, hV, _⟩ := hgraph β hβ n hn₀ U hU hmin
  have hD : T * ‖V.val‖ ≤ (T * C + 1) / R := by
    refine (mul_le_mul_of_nonneg_left hV hT).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.1.le
  have h₀ := twelve_window_pair hk V 0 (fun y => Φ y - f y) (fun y => Γ y - g y)
    (fun y hy => ((hΦ y hy).sub hf.contDiffAt).of_le (by decide))
    (fun y hy => ((hΓ y hy).sub hg.contDiffAt).of_le (by decide)) he₀ hD
  have h₁ := twelve_window_pair hk V 1 (fun y => deriv Φ y - deriv f y)
    (fun y => deriv Γ y - deriv g y)
    (fun y hy => ((hΦ y hy).derivWithin (m := 1) (by decide)).sub
      (hf.contDiffAt.derivWithin (m := 1) (by decide)))
    (fun y hy => ((hΓ y hy).derivWithin (m := 1) (by decide)).sub
      (hg.contDiffAt.derivWithin (m := 1) (by decide))) he₁ hD
  exact ⟨(le_add_of_nonneg_left hk₀).trans hKR,
    fun y hy => ⟨(h₀ y hy).1, (h₀ y hy).2, h₁ y hy⟩⟩

open LeftlineInterfaceBackgroundJointContinuityV1
local notation "P" => Ioo (0 : ℝ) 4

private theorem twelve_background (J : Set P) (hJ : IsCompact J) (K : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ∈ J, ∀ y ∈ Icc (-K) K,
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      (|f y| ≤ B - 1 ∧ |g y| ≤ B - 1) ∧
        (|deriv f y| ≤ B - 1 ∧ |deriv g y| ≤ B - 1) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hc : Continuous (fun z : J × ℝ =>
      let f := (interfaceOrbit z.1.val).1
      let g := (interfaceOrbit z.1.val).2
      ((f z.2, g z.2), (deriv f z.2, deriv g z.2))) :=
    ((scalar_joint_continuous J hJ.closure).prodMk
      (gauge_joint_continuous J hJ.closure)).prodMk
    ((scalar_velocity_joint_continuous J hJ.closure).prodMk
      (gauge_velocity_joint_continuous J hJ.closure))
  obtain ⟨B,hB⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := (univ : Set J) ×ˢ Icc (-K) K))
  refine ⟨max B 0 + 1,le_add_of_nonneg_left (le_max_right _ _),?_⟩
  intro β hβ y hy f g
  have hb := (hB (⟨β,hβ⟩,y) ⟨mem_univ _,hy⟩).trans (le_max_left B 0)
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, add_sub_cancel_right] using hb

end TwelveWindow
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
open PlanarEnergyIntegrability CutoffCancellationOrdinary

-- The background is supported on just the bounded part of the truncated ray.
private theorem twelve_moments {a R M : ℝ} (hM : 1 ≤ M) (hMR : M < R)
    {d p : ℝ → ℝ} (hd : IntegrableOn (fun y => (R + y) * d y) (Ioi (-R)))
    (hp : Integrable (renorm a p)) (hp₁ : Integrable (fun y => y * renorm a p y)) :
    IntegrableOn (fun y => (R + y) * (d y - p y)) (Ioi (-M)) ∧
    (∫ y in Ioi (-M), (R + y) * d y) =
      R * (∫ y in Ioi (-M), p y) + (∫ y in Ioi (-M), y * p y) +
        (∫ y in Ioi (-M), (R + y) * (d y - p y)) := by
  have hb : IntegrableOn ((Iio (0 : ℝ)).indicator (fun _ : ℝ => a)) (Ioi (-M)) := by
    apply (integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet).2
    rw [inter_comm, Ioi_inter_Iio]
    exact integrableOn_const measure_Ioo_lt_top.ne
  have hp₀ : IntegrableOn p (Ioi (-M)) := by
    apply (hp.integrableOn.add hb).congr_fun _ measurableSet_Ioi
    intro y _
    exact sub_add_cancel _ _
  have hdy := hd.mono_set (Ioi_subset_Ioi (neg_le_neg hMR.le))
  have hpy := (truncated_first_moment_sub_background hp₁ (zero_le_one.trans hM)).1
  have ha := hp₀.const_mul R
  have hid : (fun y => (R + y) * (d y - p y)) =
      (fun y => (R + y) * d y) - ((fun y => R * p y) + (fun y => y * p y)) := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, mul_sub, add_mul]
  rw [hid]
  refine ⟨hdy.sub (ha.add hpy), ?_⟩
  rw [integral_sub' hdy (ha.add hpy), integral_add' ha hpy, integral_const_mul]
  ring

end GiantVortex.Internal
end

public section
open MeasureTheory Set
namespace GiantVortex.Internal

-- One integrable majorant controls both signed remainders.
private theorem twelve_pair {K c d D R M C : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMR : M < R)
    (bound : ∀ w : ℝ → ℝ, IntegrableOn w (Ioi (-M)) →
      (∀ y ∈ Icc (-M) (-K), |w y| ≤ (R + y) * (D / R * (1 + -y)^7 * Real.exp (-c * (-y)^2))) →
      (∀ y ∈ Icc (-K) K, -M ≤ y → |w y| ≤ (R + y) * (D / R)) →
      (∀ y ∈ Ici K, |w y| ≤ (R + y) * (D / R * Real.exp (-d * y))) →
      |∫ y in Ioi (-M), w y| ≤ C)
    (u v : ℝ → ℝ)
    (hu : IntegrableOn (fun y => (R + y) * u y) (Ioi (-M)))
    (hv : IntegrableOn (fun y => (R + y) * v y) (Ioi (-M)))
    (hl : ∀ y ∈ Icc (-M) (-K),
      |u y| + |v y| ≤ D / R * (1 + -y)^7 * Real.exp (-c * (-y)^2))
    (hm : ∀ y ∈ Icc (-K) K, -M ≤ y → |u y| + |v y| ≤ D / R)
    (hr : ∀ y ∈ Ici K, |u y| + |v y| ≤ D / R * Real.exp (-d * y)) :
    |∫ y in Ioi (-M), (R + y) * u y| + |∫ y in Ioi (-M), (R + y) * v y| ≤ C + C := by
  have one (q : ℝ → ℝ) (hi : IntegrableOn (fun y => (R + y) * q y) (Ioi (-M)))
      (hq : ∀ y, |q y| ≤ |u y| + |v y|) :
      |∫ y in Ioi (-M), (R + y) * q y| ≤ C := by
    have lift {y b : ℝ} (hy : -M ≤ y) (h : |u y| + |v y| ≤ b) :
        |(R + y) * q y| ≤ (R + y) * b := by
      have hpos : 0 ≤ R + y := by linarith only [hMR, hy]
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left ((hq y).trans h) hpos
    exact bound _ hi (fun y hy => lift hy.1 (hl y hy))
      (fun y hy ht => lift ht (hm y hy ht))
      (fun y hy => lift (by linarith only [hM, hK, show K ≤ y from hy]) (hr y hy))
  exact add_le_add (one u hu fun _ => le_add_of_nonneg_right (abs_nonneg _))
    (one v hv fun _ => le_add_of_nonneg_left (abs_nonneg _))

end GiantVortex.Internal
end

public section
open Set
namespace GiantVortex.Internal

-- The gauge grows at most linearly on the normal end.
private theorem twelve_planar (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ∈ J,
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      (∀ y : ℝ, y ≤ -1 → |deriv f y| ≤ B ∧ |g y| ≤ B * (1 + -y)) ∧
      (∀ y : ℝ, 1 ≤ y → |deriv f y| ≤ B ∧ |g y| ≤ B) := by
  obtain ⟨c, A, hc, hA, ht⟩ := UniformPlanarDensity.compact_base_envelopes J hJ.closure
  refine ⟨A + 2, by linarith, ?_⟩
  intro β hβ f g
  obtain ⟨hl, hr⟩ := ht β hβ
  constructor
  · intro y hy
    have hu := (hl y hy).trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (sq_nonneg _))))
    have hs : Real.sqrt (β : ℝ) ≤ 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩)
    have hlin : |Real.sqrt (β : ℝ) * y| ≤ 2 * -y := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos (by linarith : y ≤ 0)]
      exact mul_le_mul_of_nonneg_right hs (by linarith)
    have hu' := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
    have hg : |g y + Real.sqrt (β : ℝ) * y| ≤ A :=
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hu'
    have hdf : |deriv f y| ≤ A :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans hu')
    refine ⟨hdf.trans (by linarith), ?_⟩
    have hsum := abs_sub (g y + Real.sqrt (β : ℝ) * y) (Real.sqrt (β : ℝ) * y)
    rw [add_sub_cancel_right] at hsum
    linarith only [hsum, hg, hlin, mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith : y ≤ 0)]
  · intro y hy
    have hu := (hr y hy).trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (zero_le_one.trans hy))))
    have hu' := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
    have hg : |g y| ≤ A := (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hu')
    have hdf : |deriv f y| ≤ A :=
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hu'
    exact ⟨hdf.trans (by linarith), hg.trans (by linarith)⟩

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section TwelveFields

/-- Convert the reflected profiles and right deficits into the differences in Lemma 12.1. -/
private theorem twelve_fields {R K M B c d : ℝ} (hK : 1 ≤ K)
    (Φ Γ f g : ℝ → ℝ)
    (hl : ∀ η ∈ Icc K M,
      let X := fun s => Φ (-s)
      let F := fun s => f (-s)
      |X η - F η| + (1 + η)⁻¹ * |deriv X η - deriv F η| ≤ B / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
      |Γ (-η) - g (-η)| ≤ B / R * (1 + η)^2)
    (hr : ∀ y ∈ Ici K,
      let H := fun s => 1 - Φ s
      let F := fun s => 1 - f s
      |Γ y - g y| + (|H y - F y| + |deriv H y - deriv F y|) ≤ B / R * Real.exp (-d * y)) :
    (∀ y ∈ Icc (-M) (-K),
      |Φ y - f y| ≤ B / R * (1 + -y)^2 * Real.exp (-c * (-y)^2) ∧
      |Γ y - g y| ≤ B / R * (1 + -y)^2 ∧
      |deriv Φ y - deriv f y| ≤ B / R * (1 + -y)^3 * Real.exp (-c * (-y)^2)) ∧
    (∀ y ∈ Ici K,
      |Φ y - f y| ≤ B / R * Real.exp (-d * y) ∧
      |Γ y - g y| ≤ B / R * Real.exp (-d * y) ∧
      |deriv Φ y - deriv f y| ≤ B / R * Real.exp (-d * y)) :=
  ⟨fun y hy =>
    have hη : -y ∈ Icc K M := ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
    have ht : 0 < 1 + -y := add_pos zero_lt_one (zero_lt_one.trans_le (hK.trans hη.1))
    have h :
        |Φ y - f y| + (1 + -y)⁻¹ * |deriv Φ y - deriv f y| ≤
          B / R * (1 + -y)^2 * Real.exp (-c * (-y)^2) ∧
        |Γ y - g y| ≤ B / R * (1 + -y)^2 := by
      simpa only [deriv_comp_neg, neg_neg, neg_sub_neg, abs_sub_comm (deriv f y) (deriv Φ y)]
        using hl (-y) hη
    have hd := (inv_mul_le_iff₀' ht).mp ((le_add_of_nonneg_left (abs_nonneg _)).trans h.1)
    ⟨(le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le) (abs_nonneg _))).trans h.1,
      h.2, hd.trans_eq (by rw [mul_right_comm _ (Real.exp _), mul_assoc (B / R), ← pow_succ])⟩,
   fun y hy =>
    have h : |Γ y - g y| + (|Φ y - f y| + |deriv Φ y - deriv f y|) ≤
        B / R * Real.exp (-d * y) := by
      simpa only [deriv_const_sub, sub_sub_sub_cancel_left, neg_sub_neg,
        abs_sub_comm (f y) (Φ y), abs_sub_comm (deriv f y) (deriv Φ y)] using hr y hy
    have hs := (le_add_of_nonneg_left (abs_nonneg _)).trans h
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs,
      (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans h,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hs⟩⟩

/-- Inclusion into the positive parameter space preserves the actual compact interval. -/
private theorem twelve_positive_family (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    let ι : Ioo (0 : ℝ) 4 → Ioi (0 : ℝ) := fun β => ⟨β.val, β.property.1⟩
    IsCompact (ι '' J) ∧ OrdConnected (ι '' J) := by
  intro ι
  have hι : Continuous ι := continuous_subtype_val.subtype_mk (fun β => β.property.1)
  refine ⟨hJ.image hι, ordConnected_def.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact ⟨⟨z.val, z.property, hzy.trans_lt y.property.2⟩, hJo.out hx hy ⟨hz.1, hz.2⟩, rfl⟩

/-- Specialize the core-window comparison to the positive logarithmic cutoff in Lemma 12.1. -/
private theorem twelve_core_window (A : ℝ) (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, A * Real.sqrt (Real.log R) < R ∧
      A * Real.sqrt (Real.log R) < R ^ (1 / 2 : ℝ) :=
  have ha := half_pos (zero_lt_one : (0 : ℝ) < 1)
  have hs := (isLittleO_log_rpow_rpow_atTop (1 / 2) ha).tendsto_div_nhds_zero.const_mul A
  ((logarithmic_window_eventually A 0 hA).and
    (hs.eventually (gt_mem_nhds ((mul_zero A).trans_lt zero_lt_one)))).mono
    fun R ⟨hw, hsmall⟩ =>
      have hR : 0 < R := zero_lt_two.trans hw.1
      have hcut : A * Real.sqrt (Real.log R) < R / 2 :=
        (lt_two_mul_self hw.2.1).trans hw.2.2
      ⟨hcut.trans (half_lt_self hR), (div_lt_one (Real.rpow_pos_of_pos hR _)).mp
        (by simpa only [Real.sqrt_eq_rpow, mul_div_assoc] using hsmall)⟩

/-- Apply the scalar clearing-out estimate with α = 1/2 on the whole logarithmic window. -/
private theorem twelve_clearing (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (ho : OrdConnected J) (A : ℝ) (hA : 0 < A) :
    ∃ K c C : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
    ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      A * Real.sqrt (Real.log R) < R ∧
      ∀ η ∈ Icc K (A * Real.sqrt (Real.log R)), U.1 (R - η) ≤ C * Real.exp (-c * η^2) :=
  let ι : Ioo (0 : ℝ) 4 → Ioi (0 : ℝ) := fun β => ⟨β.val, β.property.1⟩
  let ⟨hJplus, hJplusOrd⟩ := twelve_positive_family J hJ ho
  let ⟨L, _, c, hc, C, hC, hcore⟩ := core_clearing_out (ι '' J) hJplus hJplusOrd
  let ⟨Ng, hNg, hclear⟩ := hcore ⟨1 / 2, half_pos zero_lt_one, half_lt_self zero_lt_one⟩
  let ⟨Nr, _, hwindow⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (twelve_core_window A hA)
  ⟨max 1 L, c, C, le_max_left _ _, hc, hC, max Ng Nr, hNg.trans (le_max_left _ _),
    fun β hβ n hn U hU hmin =>
      let ⟨hng, hnr⟩ := max_le_iff.mp hn
      let ⟨hcut, hpow⟩ := hwindow β hβ n hnr U hU hmin
      ⟨hcut, fun η hη =>
        have hη₀ : 0 ≤ η := zero_le_one.trans ((le_max_left 1 L).trans hη.1)
        have hΦ := (hclear (ι β) (mem_image_of_mem ι hβ) n hng U hU hmin η
          ⟨(le_max_right _ _).trans hη.1, hη.2.trans hpow.le⟩).1
        (le_add_of_nonneg_right
          (div_nonneg (abs_nonneg _) (add_nonneg zero_le_one hη₀))).trans hΦ⟩⟩

end TwelveFields
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section TwelveDensity

private theorem twelve_square_delta {x y D S : ℝ} (hd : |x - y| ≤ D) (hs : |x + y| ≤ S) :
    |x^2 - y^2| ≤ S * D :=
  calc
    _ = |x + y| * |x - y| :=
      (congrArg (fun w : ℝ => |w|) (sq_sub_sq x y)).trans (abs_mul _ _)
    _ ≤ _ := mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg _).trans hs)

private theorem twelve_sum_delta {x y S : ℝ} (hy : |y| ≤ S) (hd : |x - y| ≤ S) :
    |x + y| ≤ 3 * S :=
  calc
    _ = |x - y + (y + y)| := by rw [← add_assoc, sub_add_cancel]
    _ ≤ |x - y| + |y + y| := abs_add_le _ _
    _ ≤ S + (S + S) := add_le_add hd ((abs_add_le _ _).trans (add_le_add hy hy))
    _ = _ := by ring

-- After factoring out q * e, the bounds for u² - a² and (z² - g²)x² have
-- degree six in t, the bound for g²(x² - f²) degree four and each potential
-- error degree two. Since t ≥ 1 they share the seventh power majorant.
private theorem twelve_density_power_sum {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) :
    3 * (B * t^6) + 3 * (B^2 * t^6) + 2 * (B^2 * t^4) + 16 * t^2 ≤ 32 * (B^2 * t^7) :=
  have ht₀ := zero_le_one.trans ht
  have h₁ : B * t^6 ≤ B^2 * t^7 :=
    mul_le_mul (le_self_pow₀ hB (by decide)) (pow_le_pow_right₀ ht (by decide))
      (pow_nonneg ht₀ _) (sq_nonneg _)
  have h₂ : B^2 * t^6 ≤ B^2 * t^7 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (sq_nonneg B)
  have h₃ : B^2 * t^4 ≤ B^2 * t^7 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (sq_nonneg B)
  have h₄ : t^2 ≤ B^2 * t^7 :=
    (pow_le_pow_right₀ ht (by decide : 2 ≤ 7)).trans
      (le_mul_of_one_le_left (pow_nonneg ht₀ _) (one_le_pow₀ hB))
  by linarith only [h₁, h₂, h₃, h₄, sq_nonneg t]

private theorem twelve_density_weight {B t e q : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t)
    (he : 0 ≤ e) (hq : 0 ≤ q) :
    (3 * (B * t^3) * (q * t^3 * e) + 8 * (q * t^2 * e)) +
      (3 * (B * t^2) * (q * t^2) * (B * t^2 * e) +
        (B * t)^2 * (2 * (q * t^2 * e)) + 8 * (q * t^2 * e))
      ≤ 32 * B^2 * q * t^7 * e :=
  have h := mul_le_mul_of_nonneg_right (twelve_density_power_sum hB ht) (mul_nonneg hq he)
  by linarith only [h]

private theorem twelve_unit_sum {x f : ℝ} (hx : |x| ≤ 1) (hf : |f| ≤ 1) :
    |x + f| ≤ 2 :=
  (abs_add_le _ _).trans ((add_le_add hx hf).trans_eq one_add_one_eq_two)

private theorem twelve_density_potential (β : Ioo (0 : ℝ) 4) {x f D : ℝ}
    (hx : |x| ≤ 1) (hf : |f| ≤ 1) (hs : |x^2 - f^2| ≤ 2 * D) :
    let V := fun w : ℝ => (β : ℝ) / 2 * (1 - w^2)^2
    |V x - V f| ≤ 8 * D :=
  let V := fun w : ℝ => (β : ℝ) / 2 * (1 - w^2)^2
  have hp {w : ℝ} (hw : |w| ≤ 1) : |1 - w^2| ≤ 1 :=
    (abs_of_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one w).mpr hw))).trans_le
      (sub_le_self _ (sq_nonneg _))
  have hd : |(1 - x^2) - (1 - f^2)| ≤ 2 * D :=
    (congrArg (fun z : ℝ => |z|) (sub_sub_sub_cancel_left (x^2) (f^2) 1)).trans_le
      ((abs_sub_comm _ _).trans_le hs)
  have hsq := twelve_square_delta hd (twelve_unit_sum (hp hx) (hp hf))
  have hb : |(β : ℝ) / 2| ≤ 2 :=
    (abs_of_pos (half_pos β.property.1)).trans_le
      ((div_le_iff₀ zero_lt_two).mpr (β.property.2.le.trans_eq (by norm_num)))
  calc
    |V x - V f| = |(β : ℝ) / 2| * |(1 - x^2)^2 - (1 - f^2)^2| :=
      (congrArg (fun z : ℝ => |z|) (mul_sub ((β : ℝ) / 2)
        ((1 - x^2)^2) ((1 - f^2)^2)).symm).trans (abs_mul _ _)
    _ ≤ 2 * (2 * (2 * D)) := mul_le_mul hb hsq (abs_nonneg _) zero_le_two
    _ = _ := by ring

-- Keep the scalar square on the gauge error, which has no Gaussian factor.
private theorem twelve_density_gauge {x f z g E G X Z : ℝ} (hx : |x| ≤ 1) (hxe : |x| ≤ E)
    (hg : |g| ≤ G) (hx₂ : |x^2 - f^2| ≤ X) (hz₂ : |z^2 - g^2| ≤ Z) :
    |z^2 * x^2 - g^2 * f^2| ≤ Z * E + G^2 * X :=
  have he : |x^2| ≤ E :=
    (abs_pow x 2).trans_le ((sq |x|).trans_le
      ((mul_le_of_le_one_left (abs_nonneg x) hx).trans hxe))
  have hg₂ : |g^2| ≤ G^2 :=
    (abs_pow g 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) hg _)
  have hz : |(z^2 - g^2) * x^2| ≤ Z * E :=
    (abs_mul _ _).trans_le (mul_le_mul hz₂ he (abs_nonneg _) ((abs_nonneg _).trans hz₂))
  have hgf : |g^2 * (x^2 - f^2)| ≤ G^2 * X :=
    (abs_mul _ _).trans_le (mul_le_mul hg₂ hx₂ (abs_nonneg _) (sq_nonneg _))
  calc
    _ = |(z^2 - g^2) * x^2 + g^2 * (x^2 - f^2)| :=
      congrArg (fun w : ℝ => |w|) (by ring)
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hz hgf)

private theorem twelve_density_add {d p d' p' D P : ℝ} (hd : |d - d'| ≤ D)
    (hp : |p - p'| ≤ P) : |(d + p) - (d' + p')| ≤ D + P :=
  (congrArg (fun w : ℝ => |w|) (add_sub_add_comm d p d' p')).trans_le
    ((abs_add_le _ _).trans (add_le_add hd hp))

private theorem twelve_density (β : Ioo (0 : ℝ) 4) {B t e q x z u f g a : ℝ}
    (hB : 1 ≤ B) (ht : 1 ≤ t) (he : 0 ≤ e) (he1 : e ≤ 1) (hq : 0 ≤ q) (hqB : q ≤ B)
    (hx : |x| ≤ 1) (hf : |f| ≤ 1) (hxe : |x| ≤ B * t^2 * e) (ha : |a| ≤ B)
    (hg : |g| ≤ B * t) (hxerr : |x - f| ≤ q * t^2 * e)
    (hzerr : |z - g| ≤ q * t^2) (huerr : |u - a| ≤ q * t^3 * e) :
    let V := fun w : ℝ => (β : ℝ) / 2 * (1 - w^2)^2
    |(u^2 + V x) - (a^2 + V f)| + |(z^2 * x^2 + V x) - (g^2 * f^2 + V f)|
      ≤ 32 * B^2 * q * t^7 * e :=
  have hB₀ := zero_le_one.trans hB
  have ht₀ := zero_le_one.trans ht
  have hu : |u + a| ≤ 3 * (B * t^3) :=
    twelve_sum_delta (ha.trans (le_mul_of_one_le_right hB₀ (one_le_pow₀ ht)))
      (huerr.trans ((mul_le_of_le_one_right (mul_nonneg hq (pow_nonneg ht₀ _)) he1).trans
        (mul_le_mul_of_nonneg_right hqB (pow_nonneg ht₀ _))))
  have hz : |z + g| ≤ 3 * (B * t^2) :=
    twelve_sum_delta (hg.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide)) hB₀))
      (hzerr.trans (mul_le_mul_of_nonneg_right hqB (sq_nonneg t)))
  have hx₂ := twelve_square_delta hxerr (twelve_unit_sum hx hf)
  have hv := twelve_density_potential β hx hf hx₂
  have hh := twelve_square_delta huerr hu
  have hj := twelve_density_gauge hx hxe hg hx₂ (twelve_square_delta hzerr hz)
  (add_le_add (twelve_density_add hh hv) (twelve_density_add hj hv)).trans
    (twelve_density_weight hB ht he hq)

end TwelveDensity
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section TwelveIntegrate

private theorem twelve_integral_of_majorant {s t : Set ℝ} {w g : ℝ → ℝ}
    (hs : MeasurableSet s) (hst : s ⊆ t) (hw : IntegrableOn w s) (hg : IntegrableOn g t)
    (h : ∀ y ∈ s, |w y| ≤ g y) :
    |∫ y in s, w y| ≤ ∫ y in t, |g y| :=
  have hga : IntegrableOn (fun y => |g y|) t := hg.abs
  abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on hw.abs (hga.mono_set hst) hs
      (fun y hy => (h y hy).trans (le_abs_self _))).trans
        (setIntegral_mono_set hga (Eventually.of_forall fun _ => abs_nonneg _)
          hst.eventuallySubset))

-- The first piece is empty when M ≤ K. The second then starts at -M.
private theorem twelve_split_ray {M K : ℝ} {w : ℝ → ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hw : IntegrableOn w (Ioi (-M))) :
    (∫ y in Ioi (-M), w y) = (∫ y in Ioc (-M) (-K), w y) +
      ((∫ y in Ioc (max (-M) (-K)) K, w y) + ∫ y in Ioi K, w y) :=
  let p := max (-M) (-K)
  have hp : -M ≤ p := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hpK : p ≤ K := max_le ((neg_nonpos.mpr (zero_le_one.trans hM)).trans hK₀)
    (neg_le_self hK₀)
  have hwp := hw.mono_set (Ioi_subset_Ioi hp)
  have hset : Ioc (-M) (-K) ∪ Ioi p = Ioi (-M) :=
    (Ioc_union_Ioi (le_refl p)).trans (congrArg Ioi (min_eq_left hp))
  have hleft := setIntegral_union (Ioc_disjoint_Ioi (le_max_right (-M) (-K)))
    measurableSet_Ioi (hw.mono_set Ioc_subset_Ioi_self) hwp
  have hright := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hwp.mono_set Ioc_subset_Ioi_self) (hwp.mono_set (Ioi_subset_Ioi hpK))
  by rw [← hset, hleft, ← Ioc_union_Ioi_eq_Ioi hpK, hright]

private theorem twelve_affine_weight {R D y x : ℝ} (hR : 1 ≤ R) (hD : 0 < D)
    (hx : 0 ≤ x) (hy : y ≤ x) :
    (R + y) * (D / R) ≤ D * (1 + x) :=
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  calc
    (R + y) * (D / R) ≤ R * (1 + x) * (D / R) :=
      mul_le_mul_of_nonneg_right
        ((add_le_add le_rfl (hy.trans (le_mul_of_one_le_left hx hR))).trans_eq
          (mul_one_add R x).symm) (div_nonneg hD.le hR₀.le)
    _ = D * (1 + x) := by rw [mul_right_comm R, mul_div_cancel₀ _ hR₀.ne']

private theorem twelve_left_weight {R D y e : ℝ} (hR : 1 ≤ R) (hD : 0 < D)
    (hy : 1 ≤ -y) (he : 0 ≤ e) :
    (R + y) * (D / R * (1 + -y)^7 * e) ≤ D * 2^7 * ((-y)^7 * e) :=
  have hy₀ : 0 ≤ -y := zero_le_one.trans hy
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hw : (R + y) * (D / R) ≤ D :=
    (mul_le_mul_of_nonneg_right (add_le_of_nonpos_right (neg_nonneg.mp hy₀))
      (div_nonneg hD.le hR₀.le)).trans_eq (mul_div_cancel₀ _ hR₀.ne')
  have hp : (1 + -y)^7 ≤ (2 * -y)^7 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one hy₀)
      ((add_le_add hy le_rfl).trans_eq (two_mul (-y)).symm) 7
  by simpa only [← mul_assoc, mul_pow] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul hw hp (pow_nonneg (add_nonneg zero_le_one hy₀) 7) hD.le) he

private theorem twelve_integrate {K c d D : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hd : 0 < d) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R M : ℝ), 1 ≤ R → 1 ≤ M → M < R →
    ∀ w : ℝ → ℝ, IntegrableOn w (Ioi (-M)) →
    (∀ y ∈ Icc (-M) (-K), |w y| ≤ (R + y) * (D / R * (1 + -y)^7 * Real.exp (-c * (-y)^2))) →
    (∀ y ∈ Icc (-K) K, -M ≤ y → |w y| ≤ (R + y) * (D / R)) →
    (∀ y ∈ Ici K, |w y| ≤ (R + y) * (D / R * Real.exp (-d * y))) →
    |∫ y in Ioi (-M), w y| ≤ C :=
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let L := fun y : ℝ => D * 2^7 * ((-y)^7 * Real.exp (-c * (-y)^2))
  let F := fun _ : ℝ => D * (1 + K)
  let G := fun y : ℝ => D * ((1 + y) * Real.exp (-d * y))
  have hiL : IntegrableOn L (Iic (-K)) :=
    (RadialCore.gaussian_moment_integrableOn 7 hc
      (hK₀.trans_eq (neg_neg K).symm)).comp_neg_Iic.const_mul (D * 2^7)
  have hiF : IntegrableOn F (Icc (-K) K) := integrableOn_const measure_Icc_lt_top.ne
  have hiG : IntegrableOn G (Ioi K) := by
    simpa only [G, IntegrableOn, sub_zero] using
      ((affine_exponential_tail_integrable hd (le_refl (0 : ℝ))).mono_set
        (Ioi_subset_Ioi hK₀.le)).const_mul D
  let C := (∫ y in Iic (-K), |L y|) +
    ((∫ y in Icc (-K) K, |F y|) + ∫ y in Ioi K, |G y|)
  ⟨|C| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one,
    fun R M hR hM _ w hw hleft hmid hright =>
    have hL : |∫ y in Ioc (-M) (-K), w y| ≤ ∫ y in Iic (-K), |L y| :=
      twelve_integral_of_majorant measurableSet_Ioc (fun _ hy => hy.2)
        (hw.mono_set Ioc_subset_Ioi_self) hiL (fun y hy =>
          (hleft y (Ioc_subset_Icc_self hy)).trans
            (twelve_left_weight hR hD
              (hK.trans ((neg_neg K).symm.le.trans (neg_le_neg hy.2))) (Real.exp_pos _).le))
    have hF : |∫ y in Ioc (max (-M) (-K)) K, w y| ≤ ∫ y in Icc (-K) K, |F y| :=
      have hsub : Ioc (max (-M) (-K)) K ⊆ Icc (-K) K :=
        fun _ hy => ⟨(le_max_right _ _).trans hy.1.le, hy.2⟩
      have hstart : Ioc (max (-M) (-K)) K ⊆ Ioi (-M) :=
        fun _ hy => (le_max_left _ _).trans_lt hy.1
      twelve_integral_of_majorant measurableSet_Ioc hsub (hw.mono_set hstart) hiF
        (fun y hy => (hmid y (hsub hy) (le_of_lt (hstart hy))).trans
          (twelve_affine_weight hR hD hK₀.le hy.2))
    have hG : |∫ y in Ioi K, w y| ≤ ∫ y in Ioi K, |G y| :=
      have hMK : -M ≤ K := (neg_nonpos.mpr (zero_le_one.trans hM)).trans hK₀.le
      twelve_integral_of_majorant measurableSet_Ioi (Subset.refl _)
        (hw.mono_set (Ioi_subset_Ioi hMK)) hiG (fun y hy =>
          (hright y (le_of_lt hy)).trans (by
            simpa only [G, ← mul_assoc] using mul_le_mul_of_nonneg_right
              (twelve_affine_weight hR hD (hK₀.le.trans (le_of_lt hy)) le_rfl)
              (Real.exp_pos (-d * y)).le))
    calc
      |∫ y in Ioi (-M), w y| = _ := congrArg (fun x : ℝ => |x|) (twelve_split_ray hM hK hw)
      _ ≤ C := (abs_add_le _ _).trans
        (add_le_add hL ((abs_add_le _ _).trans (add_le_add hF hG)))
      _ ≤ |C| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)⟩

end TwelveIntegrate

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

-- Fixed and superconducting windows use the same polynomial estimate.
private theorem twelve_flat (β : Ioo (0 : ℝ) 4) {B R w x z u f g a : ℝ}
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : |x| ≤ 1) (hf : |f| ≤ 1) (ha : |a| ≤ B) (hg : |g| ≤ B)
    (hxerr : |x - f| ≤ B / R * w) (hzerr : |z - g| ≤ B / R * w)
    (huerr : |u - a| ≤ B / R * w) :
    let V := fun t : ℝ => (β : ℝ) / 2 * (1 - t^2)^2
    |(u^2 + V x) - (a^2 + V f)| + |(z^2 * x^2 + V x) - (g^2 * f^2 + V f)|
      ≤ 32 * B^3 / R * w := by
  have hB0 := zero_le_one.trans hB
  have hq : 0 ≤ B / R := div_nonneg hB0 (zero_le_one.trans hR)
  have hqB := (mul_le_of_le_one_right hq hw1).trans (div_le_self hB0 hR)
  apply (twelve_density β hB (le_refl 1) zero_le_one (le_refl 1) (mul_nonneg hq hw) hqB hx hf
    (by simpa only [one_pow, mul_one] using hx.trans hB) ha
    (by simpa only [mul_one] using hg)
    (by simpa only [one_pow, mul_one] using hxerr)
    (by simpa only [one_pow, mul_one] using hzerr)
    (by simpa only [one_pow, mul_one] using huerr)).trans_eq
  ring

private theorem twelve_left_envelope {B C c b t η x : ℝ} (hB : 1 ≤ B)
    (hCB : C ≤ B) (hcb : c ≤ b) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hxC : x ≤ C * Real.exp (-b * η^2)) :
    |x| ≤ B * t^2 * Real.exp (-c * η^2) := by
  rw [abs_of_nonneg hx]
  have hB0 := zero_le_one.trans hB
  refine hxC.trans (mul_le_mul (hCB.trans (le_mul_of_one_le_right hB0
    (one_le_pow₀ ht))) ?_ (Real.exp_pos _).le (mul_nonneg hB0 (sq_nonneg _)))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcb) (sq_nonneg _))

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem boundary_exterior_energy_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi (-M), (R + y) * (d y - p y)
              M < R ∧ |E h H| + |E j D| ≤ C ∧
              (∫ y in Ioi (-M), (R + y) * h y) =
                R * (∫ y in Ioi (-M), H y) + (∫ y in Ioi (-M), y * H y) + E h H ∧
              (∫ y in Ioi (-M), (R + y) * j y) =
                R * (∫ y in Ioi (-M), D y) + (∫ y in Ioi (-M), y * D y) + E j D :=
by
  intro J hJ ho A hA
  obtain ⟨Kl, cl, hKl, hcl, hl⟩ := left_quant_tail_propagation J hJ ho
  obtain ⟨Kr, d, _, hd, hr⟩ := right_quant_tail_propagation J hJ ho
  obtain ⟨Kc, cc, Cc, _, hcc, hCc, Nc, hNc, clearCore⟩ := twelve_clearing J hJ ho A hA
  let K := max Kl (max Kr Kc)
  have hlk : Kl ≤ K := le_max_left _ _
  have hrk : Kr ≤ K := le_max_of_le_right (le_max_left _ _)
  have hck : Kc ≤ K := le_max_of_le_right (le_max_right _ _)
  have hK := hKl.trans hlk
  obtain ⟨L, hL, Nl, _, left⟩ := hl A K hlk
  obtain ⟨T, hT, Nr, _, right⟩ := hr K hrk
  obtain ⟨X, hX, Nx, _, mid⟩ := twelve_window J hJ ho K hK
  obtain ⟨P, hP, htail⟩ := twelve_planar J hJ
  obtain ⟨Q, hQ, hbg⟩ := twelve_background J hJ K
  let B := Cc + L + T + X + P + Q
  have hb : Cc ≤ B ∧ L ≤ B ∧ T ≤ B ∧ X ≤ B ∧ P ≤ B ∧ Q ≤ B := by
    dsimp only [B]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hCB, hLB, hTB, hXB, hPB, hQB⟩ := hb
  have hB := hP.trans hPB
  have hB0 := zero_lt_one.trans_le hB
  let c := min cc cl
  have hc : 0 < c := lt_min hcc hcl
  obtain ⟨C, hC, hbound⟩ := twelve_integrate hK hc hd (show 0 < 32 * B^3 by positivity)
  refine ⟨C + C, add_pos hC hC, max Nc (max Nl (max Nr Nx)), hNc.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ h j f g H D M hM hMA E
  obtain ⟨hnc, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnl, hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hnr, hnx⟩ := max_le_iff.mp hn''
  obtain ⟨hlt, clear'⟩ := clearCore β hβ n hnc U hU hmin
  have hMR : M < R := hMA.trans_lt hlt
  obtain ⟨hR, hwin⟩ := mid β hβ n hnx U hU hmin
  change 1 ≤ R at hR
  have hrpos := zero_lt_one.trans_le hR
  obtain ⟨S, _, _, _, hS, hhi, hji, _⟩ :=
    (exact_reduced_densities β).1 n (by omega) U hU hmin
  have he : S = R := hS (hNc.trans hnc)
  rw [he] at hhi hji
  obtain ⟨hH, hHy, hD, hDy, _⟩ := (exact_reduced_densities β).2
  obtain ⟨ih, eh⟩ := twelve_moments (a := (β : ℝ)/2) (d := h) (p := H) hM hMR hhi hH hHy
  obtain ⟨ij, ej⟩ := twelve_moments (a := (β : ℝ)/2) (d := j) (p := D) hM hMR hji hD hDy
  refine ⟨hMR, ?_, eh, ej⟩
  have hcap (y : ℝ) (hy : -M ≤ y) : |Φ y| ≤ 1 := by
    have hp : 0 < R + y := by linarith only [hMR, hy]
    rw [abs_of_nonneg (show 0 ≤ Φ y from (hU.2.2.2.1 _ hp).1)]
    exact RadialCap.scalar_le_one_of_minimum β.property.1 hU hmin _ hp
  have hf (y : ℝ) : |f y| ≤ 1 := by
    have hp := (interfaceOrbit_characterization β).2.1 y
    rw [abs_of_pos (show 0 < f y from hp.1)]
    exact hp.2.1.le
  have hleft : ∀ η ∈ Icc K M,
      let X₁ := fun s => Φ (-s)
      let F := fun s => f (-s)
      |X₁ η - F η| + (1 + η)⁻¹ * |deriv X₁ η - deriv F η| ≤
        B / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
      |Γ (-η) - g (-η)| ≤ B / R * (1 + η)^2 := by
    intro η hη X₁ F
    obtain ⟨_, hs, _, hg⟩ := left β hβ n hnl U hU hmin η ⟨hη.1, hη.2.trans hMA⟩
    have hη0 : 0 ≤ 1 + η := by linarith only [hK, hη.1]
    have hcoef := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLB hrpos.le)
      (sq_nonneg (1 + η))
    have hrate : Real.exp (-cl * η^2) ≤ Real.exp (-c * η^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right cc cl))
        (sq_nonneg _))
    constructor
    · refine le_trans ?_ (mul_le_mul hcoef hrate (Real.exp_pos _).le (by positivity))
      simpa only [X₁, Φ, f, F, sub_eq_add_neg] using hs
    · refine le_trans ?_ hcoef
      have hh := (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr hη0) (abs_nonneg _))).trans hg
      simpa only [Γ, g, sub_eq_add_neg] using hh
  have hright : ∀ y ∈ Ici K,
      let H₁ := fun s => 1 - Φ s
      let F := fun s => 1 - f s
      |Γ y - g y| + (|H₁ y - F y| + |deriv H₁ y - deriv F y|) ≤
        B / R * Real.exp (-d * y) := by
    intro y hy H₁ F
    have hy' := right β hβ n hnr U hU hmin y hy
    refine le_trans ?_ (hy'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hTB hrpos.le) (Real.exp_pos _).le))
    exact add_le_add ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨hlf, hrf⟩ := twelve_fields hK Φ Γ f g hleft hright
  refine twelve_pair hK hM hMR (hbound R M hR hM hMR)
    (fun y => h y - H y) (fun y => j y - D y) ih ij ?_ ?_ ?_
  · intro y hy
    have hη : -y ∈ Icc K M := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have ht : 1 ≤ 1 + -y := by linarith only [hη.1, hK]
    have hclear : Φ y ≤ Cc * Real.exp (-cc * (-y)^2) := by
      have hh := clear' (-y) ⟨hck.trans hη.1, hη.2.trans hMA⟩
      simpa only [Φ, sub_neg_eq_add] using hh
    have hΦ : 0 ≤ Φ y := (hU.2.2.2.1 (R + y) (by linarith only [hMR, hy.1])).1
    have hxe := twelve_left_envelope hB hCB (min_le_left cc cl) ht hΦ hclear
    obtain ⟨ha, hg⟩ := (htail β hβ).1 y (by linarith only [hy.2, hK])
    obtain ⟨hx, hz, hu⟩ := hlf y hy
    have he1 : Real.exp (-c * (-y)^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (sq_nonneg _))
    apply (twelve_density β hB ht (Real.exp_pos _).le he1
      (div_nonneg hB0.le hrpos.le) (div_le_self hB0.le hR)
      (hcap y hy.1) (hf y) hxe (ha.trans hPB)
      (hg.trans (mul_le_mul_of_nonneg_right hPB (zero_le_one.trans ht))) hx hz hu).trans_eq
    ring
  · intro y hy hym
    obtain ⟨hx, hz, hu, _⟩ := hwin y hy
    obtain ⟨⟨_, hg⟩, ha, _⟩ := hbg β hβ y hy
    have hq : Q - 1 ≤ B := (sub_le_self Q zero_le_one).trans hQB
    have hxB : X / R ≤ B / R * 1 := by
      rw [mul_one]
      exact div_le_div_of_nonneg_right hXB hrpos.le
    apply (twelve_flat β hB hR zero_le_one (le_refl 1) (hcap y hym) (hf y)
      (ha.trans hq) (hg.trans hq) (hx.trans hxB) (hz.trans hxB) (hu.trans hxB)).trans_eq
    exact mul_one _
  · intro y hy
    have hy1 := hK.trans (show K ≤ y from hy)
    obtain ⟨ha, hg⟩ := (htail β hβ).2 y hy1
    obtain ⟨hx, hz, hu⟩ := hrf y hy
    have hw : Real.exp (-d * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
        (zero_le_one.trans hy1))
    exact twelve_flat β hB hR (Real.exp_pos _).le hw
      (hcap y (by linarith only [hM, hy1])) (hf y) (ha.trans hPB) (hg.trans hPB) hx hz hu

end GiantVortex.Internal
end
