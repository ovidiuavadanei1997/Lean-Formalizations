module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.QualitativeBoundaryV1
import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import GiantVortex.NonlinearLeftPolynomialBounds
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GiantVortex.ExteriorBesselPhysicalSources
import GiantVortex.Frozen.InterfaceRightTailAsymptoticsV1
import GiantVortex.PlanarEnergyBounds
import GiantVortex.RadialScalarCapBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import GiantVortex.AffineExponentialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Qualitative comparison of the two reduced densities on a fixed window.
The unscaled first moments are bounded independently of the tolerance. -/

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section NineCompact

open LeftlineInterfaceBackgroundJointContinuityV1
local notation "P" => Ioo (0 : ℝ) 4

-- A failure of a common threshold would give a contradicting sequence
-- of minimizing pairs at their own couplings and magnetic radii.
private theorem nine_compact_qual (J : Set P) (hJ : IsCompact J)
    {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let Φ := fun y => U.1 (R + y)
      let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      ∀ y ∈ Icc (-K) K,
        |Φ y - f y| + |Γ y - g y| + |deriv Φ y - deriv f y| + |deriv Γ y - deriv g y| < η := by
  classical
  by_contra h
  push Not at h
  choose β hβ n hn U hU hmin hbad using fun j : ℕ => h (max 2 j) (le_max_left _ _)
  have hn₂ : ∀ j, 2 ≤ n j := fun j => (le_max_left 2 j).trans (hn j)
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun j => (le_max_right 2 j).trans (hn j)) tendsto_id
  obtain ⟨j,hj⟩ := (qualitative_boundary_convergence.2 J hJ β hβ n hn₂ ht
    U hU hmin K hK.le η hη).exists
  exact hbad j hj

private theorem nine_compact_radius (J : Set P) (hJ : IsCompact J) {T : ℝ} (hT : 0 ≤ T) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      T ≤ radialMagneticRadius (hN.trans hn) β.property.1 hU hmin := by
  obtain ⟨b,hb,hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn (fun β : P => (β : ℝ)) J)
    (fun β _ => β.property.1)
  obtain ⟨N,hN,hr⟩ := RadialCore.exists_uniform_radius_ge b hb T hT
  refine ⟨N,hN,?_⟩
  intro β hβ n hn U hU hmin
  have h := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl
  exact hr n hn β (hbJ β hβ) β.property.2.le U hU hmin _ h.1 h.2

private theorem nine_compact_background (J : Set P) (hJ : IsCompact J) (K : ℝ) :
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

private theorem nine_compact_square {u v B t : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hd : |u - v| ≤ t) : |u ^ 2 - v ^ 2| ≤ 2 * B * t := by
  rw [sq_sub_sq, abs_mul]
  have hs : |u + v| ≤ 2 * B :=
    (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (two_mul B).symm)
  exact mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg _).trans hs)

-- Both densities have the form u² + (β/2) v². The same bounds apply to
-- u = Φ' and u = Γ Φ, with v = 1 - Φ² in each case.
private theorem nine_compact_quadratic (β : P) {u v a b C t : ℝ}
    (hu : |u| ≤ C) (hv : |v| ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C)
    (h₁ : |u - a| ≤ t) (h₂ : |v - b| ≤ t) :
    |u ^ 2 + (β : ℝ) / 2 * v ^ 2| ≤ 3 * C ^ 2 ∧
    |(u ^ 2 + (β : ℝ) / 2 * v ^ 2) - (a ^ 2 + (β : ℝ) / 2 * b ^ 2)| ≤ 6 * C * t := by
  have hβ : |(β : ℝ) / 2| ≤ 2 := by
    rw [abs_of_pos (half_pos β.property.1)]
    linarith only [β.property.2]
  have sq {x : ℝ} (hx : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (sq hu) (mul_le_mul hβ (sq hv) (abs_nonneg _)
      (by norm_num))).trans_eq (by ring)
  · rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (nine_compact_square hu ha h₁)
      (mul_le_mul hβ (nine_compact_square hv hb h₂) (abs_nonneg _)
        (by norm_num))).trans_eq (by ring)

private theorem nine_compact_density (β : P) {x z u f g a B t : ℝ}
    (hB : 1 ≤ B) (ht : t ≤ 1) (hf : |f| ≤ B - 1) (hg : |g| ≤ B - 1)
    (ha : |a| ≤ B - 1) (hd : |x - f| + |z - g| + |u - a| ≤ t) :
    let C := 1 + B ^ 2
    let V := fun y : ℝ => (β : ℝ) / 2 * (1 - y ^ 2) ^ 2
    (|u ^ 2 + V x| ≤ 3 * C ^ 2 ∧
      |(u ^ 2 + V x) - (a ^ 2 + V f)| ≤ 6 * C * (2 * B * t)) ∧
    (|z ^ 2 * x ^ 2 + V x| ≤ 3 * C ^ 2 ∧
      |(z ^ 2 * x ^ 2 + V x) - (g ^ 2 * f ^ 2 + V f)| ≤ 6 * C * (2 * B * t)) := by
  intro C V
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBC : B ≤ C := by dsimp only [C]; nlinarith only [hB]
  have hC : B ^ 2 ≤ C := le_add_of_nonneg_left zero_le_one
  have hf' : |f| ≤ B := hf.trans (sub_le_self _ zero_le_one)
  have hg' : |g| ≤ B := hg.trans (sub_le_self _ zero_le_one)
  have hsum := (le_add_of_nonneg_right (abs_nonneg _)).trans hd
  have hxf := (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
  have hzg := (le_add_of_nonneg_left (abs_nonneg _)).trans hsum
  have hua := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hd
  have lift {p q : ℝ} (hq : |q| ≤ B - 1) (hp : |p - q| ≤ t) : |p| ≤ B := by
    have h : |p| ≤ |p - q| + |q| := by
      simpa only [sub_add_cancel] using abs_add_le (p - q) q
    linarith only [h,hp,hq,ht]
  have hx := lift hf hxf
  have hz := lift hg hzg
  have hu := lift ha hua
  have pot {p : ℝ} (hp : |p| ≤ B) : |1 - p ^ 2| ≤ C := by
    have h := abs_sub_le 1 0 (p ^ 2)
    rw [sub_zero, zero_sub, abs_neg, abs_one, abs_pow] at h
    exact h.trans (add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) hp _))
  have hp : |(1 - x ^ 2) - (1 - f ^ 2)| ≤ 2 * B * t := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact nine_compact_square hx hf' hxf
  constructor
  · have hu' : |u - a| ≤ 2 * B * t := hua.trans (le_mul_of_one_le_left
      ((abs_nonneg _).trans hua) (by linarith only [hB]))
    exact nine_compact_quadratic β (hu.trans hBC) (pot hx)
      ((ha.trans (sub_le_self _ zero_le_one)).trans hBC) (pot hf') hu' hp
  · have prod {p q : ℝ} (hp : |p| ≤ B) (hq : |q| ≤ B) : |p * q| ≤ C := by
      rw [abs_mul]
      exact (mul_le_mul hp hq (abs_nonneg _) hB₀).trans ((sq B).symm.le.trans hC)
    have hprod : |z * x - g * f| ≤ 2 * B * t := by
      refine (NonlinearLeft.abs_mul_sub_mul_le hz hf').trans ?_
      exact (mul_le_mul_of_nonneg_left hsum hB₀).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB]) ((abs_nonneg _).trans hua))
    rw [← mul_pow, ← mul_pow]
    exact nine_compact_quadratic β (prod hz hx) (pot hx) (prod hg' hf') (pot hf') hprod hp

-- Integrate the uniform difference and the first moment separately.
private theorem nine_compact_integral {M K A ε R : ℝ}
    (hM : 0 < M) (hK : M ≤ K) (hR : 0 < R)
    {d p : ℝ → ℝ} (hd : ContinuousOn d (Icc (-M) K)) (hp : ContinuousOn p (Icc (-M) K))
    (hb : ∀ y ∈ Icc (-M) K, |d y| ≤ A ∧ |d y - p y| ≤ ε) :
    |(∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)) / R| ≤
      ε * (K + M) + K * A * (K + M) / R := by
  have hK₀ : 0 ≤ K := hM.le.trans hK
  have hdif : IntegrableOn (fun y => R * (d y - p y)) (Ioc (-M) K) :=
    (continuousOn_const.mul (hd.sub hp)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmom : IntegrableOn (fun y => y * d y) (Ioc (-M) K) :=
    (continuousOn_id.mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he :
      (∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)) / R =
        (∫ y in Ioc (-M) K, d y - p y) + (∫ y in Ioc (-M) K, y * d y) / R := by
    have hid (y : ℝ) : (R + y) * d y - R * p y = R * (d y - p y) + y * d y := by ring
    simp only [hid]
    rw [integral_add hdif hmom, integral_const_mul, add_div, mul_div_cancel_left₀ _ hR.ne']
  have bound (q : ℝ → ℝ) (C : ℝ) (hq : ∀ y ∈ Icc (-M) K, |q y| ≤ C) :
      |∫ y in Ioc (-M) K, q y| ≤ C * (K + M) := by
    have hq' (y : ℝ) (hy : y ∈ Ioc (-M) K) : ‖q y‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact hq y (Ioc_subset_Icc_self hy)
    simpa only [Real.norm_eq_abs, Real.volume_real_Ioc_of_le ((neg_le_self hM.le).trans hK),
      sub_neg_eq_add] using norm_setIntegral_le_of_norm_le_const
        (μ := volume) measure_Ioc_lt_top hq'
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (bound _ _ (fun y hy => (hb y hy).2)) ?_)
  rw [abs_div, abs_of_pos hR]
  refine div_le_div_of_nonneg_right (bound _ _ ?_) hR.le
  intro y hy
  rw [abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨(neg_le_neg hK).trans hy.1,hy.2⟩)
    (hb y hy).1 (abs_nonneg _) hK₀

private theorem nine_compact_continuous (b : ℝ) {S : Set ℝ} {u v : ℝ → ℝ}
    (hu : ∀ y ∈ S, ContDiffAt ℝ 2 u y)
    (hv : ∀ y ∈ S, ContDiffAt ℝ 2 v y) :
    ContinuousOn (fun y => (deriv u y)^2 + b / 2 * (1 - (u y)^2)^2) S ∧
    ContinuousOn (fun y => (v y)^2 * (u y)^2 + b / 2 * (1 - (u y)^2)^2) S := by
  have hdu : ContinuousOn (deriv u) S := fun y hy =>
    ((hu y hy).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hcu : ContinuousOn u S :=
    fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v S :=
    fun y hy => (hv y hy).continuousAt.continuousWithinAt
  have hpot : ContinuousOn (fun y => b / 2 * (1 - (u y)^2)^2) S :=
    continuousOn_const.mul ((continuousOn_const.sub (hcu.pow 2)).pow 2)
  exact ⟨(hdu.pow 2).add hpot, ((hcv.pow 2).mul (hcu.pow 2)).add hpot⟩

private theorem nine_compact (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (M K δ : ℝ) (hM : 1 ≤ M) (hK : M ≤ K) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
            let r := fun (d p : ℝ → ℝ) => ∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)
            M < R ∧ 1 ≤ R ∧ |r h H / R| + |r j D / R| < δ := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hK₀ : 0 < K := hM₀.trans_le hK
  obtain ⟨B,hB,hbg⟩ := nine_compact_background J hJ K
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let C := 1 + B ^ 2
  let A := 3 * C ^ 2
  let ε := δ / 8 / (K + M)
  let t := min 1 (ε / (6 * C) / (2 * B))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have hsmall : 6 * C * (2 * B * t) ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 6 * C)).mp
      ((le_div_iff₀' (by positivity : 0 < 2 * B)).mp (min_le_right _ _))
  obtain ⟨N₁,hN₁,hqual⟩ := nine_compact_qual J hJ hK₀ ht
  obtain ⟨N₂,_,hrad⟩ := nine_compact_radius J hJ
    (show 0 ≤ max (K + 1) (K * A * (K + M) / (δ / 8)) from
      (by positivity : 0 ≤ K + 1).trans (le_max_left _ _))
  refine ⟨max N₁ N₂,hN₁.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ h j f g H D r
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hr : max (K + 1) (K * A * (K + M) / (δ / 8)) ≤ R := hrad β hβ n hn₂ U hU hmin
  obtain ⟨hRK,hRA⟩ := max_le_iff.mp hr
  have hMR : M < R := by linarith only [hK,hRK]
  have hR : 0 < R := hM₀.trans hMR
  refine ⟨hMR,hM.trans hMR.le,?_⟩
  have hpos (y : ℝ) (hy : y ∈ Icc (-M) K) : 0 < R + y := by
    linarith only [hMR,hy.1]
  obtain ⟨hφ,ha,_⟩ := RadialVariation.classical_equations_of_minimum
    ((by decide : 1 ≤ 2).trans (hN₁.trans hn₁)) hU hmin
  obtain ⟨hc,jc⟩ := nine_compact_continuous (S := Icc (-M) K) (u := Φ) (v := Γ) β
    (fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy))
    (fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy))
  have hfg := ((interfaceOrbit_characterization β).1 _).mpr rfl
  obtain ⟨Hc,Dc⟩ := nine_compact_continuous (S := Icc (-M) K) (u := f) (v := g) β
    (fun _ _ => hfg.1.contDiffAt) (fun _ _ => hfg.2.1.contDiffAt)
  have point (y : ℝ) (hy : y ∈ Icc (-M) K) :
      (|h y| ≤ A ∧ |h y - H y| ≤ ε) ∧ (|j y| ≤ A ∧ |j y - D y| ≤ ε) := by
    have hy' : y ∈ Icc (-K) K := ⟨(neg_le_neg hK).trans hy.1,hy.2⟩
    obtain ⟨⟨hf,hg⟩,hf',_⟩ := hbg β hβ y hy'
    have he : |Φ y - f y| + |Γ y - g y| + |deriv Φ y - deriv f y| +
        |deriv Γ y - deriv g y| < t := hqual β hβ n hn₁ U hU hmin y hy'
    have hd := nine_compact_density β hB (show t ≤ 1 from min_le_left _ _) hf hg hf'
      ((le_add_of_nonneg_right (abs_nonneg _)).trans he.le)
    exact ⟨⟨hd.1.1,hd.1.2.trans hsmall⟩,⟨hd.2.1,hd.2.2.trans hsmall⟩⟩
  have hh : |r h H / R| ≤ ε * (K + M) + K * A * (K + M) / R :=
    nine_compact_integral hM₀ hK hR hc Hc (fun y hy => (point y hy).1)
  have hj : |r j D / R| ≤ ε * (K + M) + K * A * (K + M) / R :=
    nine_compact_integral hM₀ hK hR jc Dc (fun y hy => (point y hy).2)
  have h₁ : ε * (K + M) = δ / 8 := div_mul_cancel₀ _ (add_pos hK₀ hM₀).ne'
  have h₂ : K * A * (K + M) / R ≤ δ / 8 :=
    (div_le_iff₀ hR).mpr ((div_le_iff₀' (by positivity : 0 < δ / 8)).mp hRA)
  linarith only [hh,hj,h₁,h₂,hδ]

end NineCompact
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section NineDecay
open RadialExterior PlanarEnergyLocal

private theorem nine_decay_unweight {a c A y x : ℝ} (hy : 0 ≤ y) (ha : c ≤ a)
    (hx : |Real.exp (a * y) * x| ≤ A) : |x| ≤ A * Real.exp (-c * y) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  rw [abs_mul, Real.abs_exp] at hx
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hy)) (abs_nonneg x)).trans hx

-- In the magnetic density the derivative square is replaced by the product square.
private theorem nine_decay_density {β f p g A E : ℝ} (hb : 0 ≤ β) (hb4 : β ≤ 4)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hA : 0 ≤ A) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hx : |1 - f| ≤ A * E) (hp : |p| ≤ A * E) (hg : |g| ≤ A * E) :
    |p ^ 2 + β / 2 * (1 - f ^ 2) ^ 2| + |g ^ 2 * f ^ 2 + β / 2 * (1 - f ^ 2) ^ 2| ≤
      18 * A ^ 2 * E := by
  have hgf : |g * f| ≤ A * E := by
    rw [abs_mul, abs_of_nonneg hf]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf1).trans hg
  have hd {x : ℝ} (h : |x| ≤ A * E) : |densityH β f x| ≤ 9 * A ^ 2 * E :=
    (PlanarEnergyBounds.h_right_bound hb hf hf1 hA hE hE1 hx h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hb4] : 1 + 2 * β ≤ 9) (sq_nonneg _)) hE)
  have hsum := add_le_add (hd hp) (hd hgf)
  rw [densityH, densityH, mul_pow, ← add_mul, ← add_mul] at hsum
  norm_num at hsum
  exact hsum

-- Recover the value and first derivative from a relative right-tail remainder.
private theorem nine_decay_relative {u : ℝ → ℝ} {a c A B L y : ℝ}
    (hu : DifferentiableAt ℝ u y) (hy : 0 ≤ y)
    (hc : 0 < c) (hca : c ≤ a) (ha : a ≤ 4)
    (hA : 0 < A) (hB : A ≤ B) (hL : 0 < L)
    (hv : |u y / (A * Real.exp (-a * y)) - 1| ≤ L)
    (hd : |deriv (fun t => u t / (A * Real.exp (-a * t)) - 1) y| ≤ L) :
    |u y| ≤ B * (4 * (L + 1) + L) * Real.exp (-c * y) ∧
    |deriv u y| ≤ B * (4 * (L + 1) + L) * Real.exp (-c * y) := by
  let e := fun t => A * Real.exp (-a * t)
  let v := fun t => u t / e t - 1
  have he (t : ℝ) : 0 < e t := mul_pos hA (Real.exp_pos _)
  have hu' : (fun t => e t * (v t + 1)) = u := by
    funext t
    exact (congrArg (e t * ·) (sub_add_cancel (u t / e t) 1)).trans
      (mul_div_cancel₀ _ (he t).ne')
  have hde : HasDerivAt e (-a * e y) y := by
    have h := ((((hasDerivAt_id y).const_mul (-a)).exp).const_mul A)
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by dsimp only [e]; ring)
  have hdv : DifferentiableAt ℝ v y :=
    (hu.div hde.differentiableAt (he y).ne').sub_const 1
  have hdu : deriv u y = e y * (-a * (v y + 1) + deriv v y) := by
    have h := hde.fun_mul (hdv.hasDerivAt.add_const 1)
    rw [hu'] at h
    exact (h.congr_deriv (by ring)).deriv
  have hv1 : |v y + 1| ≤ L + 1 :=
    (abs_add_le _ _).trans (add_le_add hv (le_of_eq abs_one))
  have hbound {z : ℝ} (hz : |z| ≤ 4 * (L + 1) + L) :
      |e y * z| ≤ B * (4 * (L + 1) + L) * Real.exp (-c * y) := by
    have heb : e y ≤ B * Real.exp (-c * y) :=
      mul_le_mul hB (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hca) hy))
        (Real.exp_pos _).le (hA.le.trans hB)
    rw [abs_mul, abs_of_pos (he y), mul_right_comm B]
    exact mul_le_mul heb hz (abs_nonneg _) ((he y).le.trans heb)
  constructor
  · exact (congrArg abs (congrFun hu' y).symm).le.trans
      (hbound (hv1.trans (by linarith only [hL])))
  · rw [hdu]
    apply hbound
    refine (abs_add_le _ _).trans (add_le_add ?_ hd)
    rw [abs_mul, abs_neg, abs_of_pos (hc.trans_le hca)]
    exact mul_le_mul ha hv1 (abs_nonneg _) (by norm_num)

private theorem nine_decay_planar (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ Z P : ℝ, 0 < P ∧ ∀ β ∈ J, ∀ y : ℝ, 0 ≤ y → Z ≤ y →
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      |(deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2| +
        |(g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2| ≤ P * Real.exp (-ρ * y) := by
  obtain ⟨G, H, hp, hG, hH, _, htail⟩ := interface_right_tail_asymptotics
  obtain ⟨δ, hδ, horders⟩ := htail J hJ.closure
  obtain ⟨L, Z, hL, hrel⟩ := horders 1
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn (hG.add hH).continuousOn
  let A := max 1 B * (4 * (L + 1) + L)
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  refine ⟨Z, 18 * A ^ 2, by positivity, ?_⟩
  intro β hβ y hy hZ f g
  have hsum : G β + H β ≤ max 1 B := by
    have hb : G β + H β ≤ B := by
      simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (add_pos (hp β).1 (hp β).2)]
        using hB β hβ
    exact hb.trans (le_max_right _ _)
  have hBG := (le_add_of_nonneg_right (hp β).2.le).trans hsum
  have hBH := (le_add_of_nonneg_left (hp β).1.le).trans hsum
  have hcommon : L * Real.exp (-δ * y) ≤ L := mul_le_of_le_one_right hL.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hy))
  have hv := (hrel β hβ 0 (by decide) y hZ).trans hcommon
  have hd := (hrel β hβ 1 le_rfl y hZ).trans hcommon
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hv hd
  obtain ⟨hm, hm4, hμ, hμ4, _⟩ := exterior_bessel_rate_margins J hρ hgap β hβ
  have hsol := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hdg : DifferentiableAt ℝ g y := hsol.2.1.differentiable (by norm_num) y
  have hdf : DifferentiableAt ℝ f y := hsol.1.differentiable (by norm_num) y
  have hg := (nine_decay_relative hdg hy hρ hm hm4 (hp β).1 hBG hL
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hv)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hd)).1
  have hdefect := nine_decay_relative (hdf.hasDerivAt.const_sub 1).differentiableAt
    hy hρ hμ hμ4 (hp β).2 hBH hL
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hv)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hd)
  have hder := hdefect.2
  rw [(hdf.hasDerivAt.const_sub 1).deriv, abs_neg] at hder
  have hs := (interfaceOrbit_characterization β).2.1 y
  exact nine_decay_density β.property.1.le β.property.2.le hs.1.le hs.2.1.le
    hA.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) hy))
    hdefect.1 hder hg

private theorem nine_decay (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (hJo : OrdConnected J) :
    ∃ K₀ c C : ℝ, 1 ≤ K₀ ∧ 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
            ∀ y ∈ Ici K₀, |h y| + |j y| + |H y| + |D y| ≤ C * Real.exp (-c * y) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, 1, le_rfl, zero_lt_one, zero_lt_one, 2, le_rfl,
      fun β hβ => ((Set.notMem_empty β) hβ).elim⟩
  obtain ⟨ρ, hρ, hgap⟩ := exists_exterior_bessel_spectral_gap J hJ hne
  -- The reduced jets evaluate Lemma 8.1 at its single fixed entry point.
  obtain ⟨Y, hY, A, hA, N, hN, jets⟩ :=
    exists_uniform_physical_reduced_jets J hJ hJo ρ hρ hgap
  obtain ⟨Z, P, hP, planar⟩ := nine_decay_planar J hJ hρ hgap
  refine ⟨max Y Z, ρ, 18 * A ^ 2 + P, hY.trans (le_max_left _ _),
    hρ, by positivity, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ h j f g H D y hy
  have hYy : Y ≤ y := (le_max_left _ _).trans hy
  have hy0 := zero_le_one.trans (hY.trans hYy)
  have hR : 0 < R := ((radialMagneticRadius_characterization
    (hN.trans hn) β.property.1 hU hmin R).mpr rfl).1
  have hr := add_pos_of_pos_of_nonneg hR hy0
  have hΦ0 : 0 ≤ Φ y := (hU.2.2.2.1 _ hr).1
  have hΦ1 : Φ y ≤ 1 := RadialCap.scalar_le_one_of_minimum β.property.1 hU hmin _ hr
  have hdΦ : DifferentiableAt ℝ Φ y :=
    (RadialTranslationCalculus.contDiffAt_translate
      (RadialVariation.scalar_regularity_of_minimum hU hmin).1 hr).differentiableAt
        (by norm_num)
  have hjet := jets β hβ n hn U hU hmin y hYy
  have hval := hjet 0 (by decide)
  have hder := (hjet 1 (by decide)).2
  simp only [iteratedDeriv_zero] at hval
  simp only [iteratedDeriv_one] at hder
  change |Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * y) *
    deriv (fun t => 1 - Φ t) y| ≤ A at hder
  rw [(hdΦ.hasDerivAt.const_sub 1).deriv, mul_neg, abs_neg] at hder
  obtain ⟨_, _, _, _, hm, hμ, _⟩ := exterior_bessel_rate_margins J hρ hgap β hβ
  have hρ3 : ρ ≤ 3 * ρ := by linarith only [hρ]
  have hrad : |h y| + |j y| ≤ 18 * A ^ 2 * Real.exp (-ρ * y) :=
    nine_decay_density β.property.1.le β.property.2.le hΦ0 hΦ1 hA.le
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) hy0))
      (nine_decay_unweight hy0 (hρ3.trans hμ.le) hval.2)
      (nine_decay_unweight hy0 (hρ3.trans hμ.le) hder)
      (nine_decay_unweight hy0 (hρ3.trans hm.le) hval.1)
  rw [add_assoc (|h y| + |j y|), add_mul]
  exact add_le_add hrad (planar β hβ y hy0 ((le_max_right _ _).trans hy))

end NineDecay
end GiantVortex.Internal
end

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.Internal

private theorem nine_envelope_zero {c : ℝ} (hc : 0 < c) (K₀ D : ℝ) :
    Tendsto (fun M : ℝ => D * (1 + max K₀ (M+1)) * Real.exp (-c * max K₀ (M+1)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℝ => max K₀ (M+1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with M hM
    exact le_trans (by linarith : b ≤ M+1) (le_max_right _ _)
  have he (k : ℕ) : Tendsto (fun x : ℝ => x^k * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc
  have h := ((((he 0).add (he 1)).const_mul D).comp ht)
  simp only [zero_add, mul_zero] at h
  exact h.congr fun M => by dsimp only [Function.comp_def]; ring

-- The shift by K factors out the boundary exponential before the moment integral.
private theorem nine_affine_bound {c C K R y : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y) :
    (R + y) * (C * Real.exp (-c * y)) ≤
      (R * C * (1 + K) * Real.exp (-c * K)) * (1 + y - K) * Real.exp (-c * (y - K)) := by
  have hy0 := hK.trans hy
  have hle : R + y ≤ R * (1 + K) * (1 + y - K) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hR) hy0,
      mul_nonneg (mul_nonneg (zero_le_one.trans hR) hK) (sub_nonneg.mpr hy)]
  refine (mul_le_mul_of_nonneg_right hle (mul_nonneg hC (Real.exp_pos _).le)).trans ?_
  rw [show -c * y = -c * K + -c * (y - K) by ring, Real.exp_add]
  exact le_of_eq (by ring)

private theorem nine_tail_estimate {c C K R : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hK : 0 ≤ K) (hR : 1 ≤ R) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici K))
    (h : ∀ y ∈ Ici K, |g y| ≤ (R + y) * (C * Real.exp (-c * y))) :
    IntegrableOn g (Ioi K) ∧ |∫ y in Ioi K, g y| ≤
      R * C * (1 + K) * Real.exp (-c * K) * (1 / c + 1 / c^2) := by
  have hr := zero_lt_one.trans_le hR
  exact affine_exponential_dominated_tail_Ioi hc hK (by positivity) hg
    (fun y hy => (h y hy).trans (nine_affine_bound hC.le hK hR hy))

private theorem nine_tail_split {R M K c C : ℝ}
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hK : 0 ≤ K) (hc : 0 < c) (hC : 0 < C)
    {d p : ℝ → ℝ} (hd : ContinuousOn d (Ici (-M))) (hp : Continuous p)
    (hb : ∀ y ∈ Ici K, |d y| + |p y| ≤ C * Real.exp (-c * y)) :
    let g := fun y => (R + y) * d y - R * p y
    (∫ y in Ioi (-M), (R + y) * d y) = R * (∫ y in Ioi (-M), p y) +
      (∫ y in Ioc (-M) K, g y) + (∫ y in Ioi K, g y) ∧
    |∫ y in Ioi K, g y| ≤ R * C * (1 + K) * Real.exp (-c * K) * (1 / c + 1 / c^2) := by
  intro g
  let f := fun y => (R + y) * d y
  have hmk : -M ≤ K := by linarith
  have hr := zero_lt_one.trans_le hR
  have hf : ContinuousOn f (Ici (-M)) := (continuousOn_const.add continuousOn_id).mul hd
  have hg : ContinuousOn g (Ici (-M)) := hf.sub (continuousOn_const.mul hp.continuousOn)
  have hc' (y : ℝ) (hy : y ∈ Ici K) :
      |f y| + R * |p y| ≤ (R + y) * (C * Real.exp (-c * y)) := by
    have hy' := hK.trans hy
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (add_nonneg hr.le hy')]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb y hy) (add_nonneg hr.le hy'))
    linarith only [mul_nonneg hy' (abs_nonneg (p y))]
  have hi {q : ℝ → ℝ} (hq : ContinuousOn q (Ici (-M)))
      (hv : ∀ y ∈ Ici K, |q y| ≤ (R + y) * (C * Real.exp (-c * y))) :
      IntegrableOn q (Ioi (-M)) := by
    have h₁ : IntegrableOn q (Icc (-M) K) := (hq.mono (show Icc (-M) K ⊆ Ici (-M) from fun _ hy => hy.1)).integrableOn_Icc
    have h₂ := (nine_tail_estimate hc hC hK hR (hq.mono (Ici_subset_Ici.mpr hmk)) hv).1
    rw [← Ioc_union_Ioi_eq_Ioi hmk]
    exact (h₁.mono_set Ioc_subset_Icc_self).union h₂
  have hfi := hi hf (fun y hy => (le_add_of_nonneg_right
    (mul_nonneg hr.le (abs_nonneg _))).trans (hc' y hy))
  have hpi := hi hp.continuousOn (fun y hy => (le_mul_of_one_le_left (abs_nonneg _) hR).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (hc' y hy)))
  have hgi : IntegrableOn g (Ioi (-M)) := hfi.sub (hpi.const_mul R)
  have he := (nine_tail_estimate hc hC hK hR (hg.mono (Ici_subset_Ici.mpr hmk)) (by
    intro y hy
    refine (abs_sub _ _).trans ?_
    rw [abs_mul R, abs_of_pos hr]
    exact hc' y hy))
  refine ⟨?_, he.2⟩
  have hs : (∫ y in Ioi (-M), g y) = (∫ y in Ioc (-M) K, g y) + ∫ y in Ioi K, g y := by
    rw [← Ioc_union_Ioi_eq_Ioi hmk]
    exact setIntegral_union (disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv))
      measurableSet_Ioi (hgi.mono_set Ioc_subset_Ioi_self) he.1
  have hid : (∫ y in Ioi (-M), g y) =
      (∫ y in Ioi (-M), (R + y) * d y) - R * (∫ y in Ioi (-M), p y) := by
    rw [← integral_const_mul]
    exact integral_sub hfi (hpi.const_mul R)
  linarith only [hs, hid]

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem preliminary_boundary_exterior_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M : ℝ, 1 ≤ M → 0 < ε M ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
            let K := max K₀ (M + 1)
            let r := fun (d p : ℝ → ℝ) => ∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)
            let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi K, ((R + y) * d y - R * p y)
            M < R ∧
            (∫ y in Ioi (-M), (R + y) * h y) = R * (∫ y in Ioi (-M), H y) + r h H + E h H ∧
            (∫ y in Ioi (-M), (R + y) * j y) = R * (∫ y in Ioi (-M), D y) + r j D + E j D ∧
            |r h H / R| + |r j D / R| < δ ∧ |E h H| + |E j D| ≤ R * ε M :=
by
  intro J hJ hJo
  obtain ⟨K₀, c, C, hK₀, hc, hC, Ne, hNe, hext⟩ := nine_decay J hJ hJo
  let B := 2 * C * (1 / c + 1 / c^2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨K₀, hK₀, _, nine_envelope_zero hc K₀ B, ?_⟩
  intro M hM
  let K := max K₀ (M+1)
  have hKM : M ≤ K := le_trans (by linarith : M ≤ M+1) (le_max_right _ _)
  have hK : 0 < K := (zero_lt_one.trans_le hM).trans_le hKM
  refine ⟨show 0 < B * (1 + K) * Real.exp (-c * K) by positivity, ?_⟩
  intro δ hδ
  obtain ⟨Nw, _, hwin⟩ := nine_compact J hJ M K δ hM hKM hδ
  refine ⟨max Ne Nw, hNe.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ h j f g H D _ r E
  obtain ⟨hne, hnw⟩ := max_le_iff.mp hn
  obtain ⟨hMR, hR, hsmall⟩ := hwin β hβ n hnw U hU hmin
  have hdec := hext β hβ n hne U hU hmin
  have hpos (y : ℝ) (hy : y ∈ Ici (-M)) : 0 < R + y := by
    linarith only [hMR, show -M ≤ y from hy]
  obtain ⟨hφ, ha, _⟩ := RadialVariation.classical_equations_of_minimum
    ((by decide : 1 ≤ 2).trans (hNe.trans hne)) hU hmin
  obtain ⟨hch, hcj⟩ := nine_compact_continuous (S := Ici (-M)) (u := Φ) (v := Γ) β
    (fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy))
    (fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy))
  obtain ⟨_, hH, hD⟩ := PlanarEnergyLocal.canonical_densities_continuous β
  have hfull (y : ℝ) (hy : y ∈ Ici K) :
      |h y| + |j y| + |H y| + |D y| ≤ C * Real.exp (-c * y) :=
    hdec y ((le_max_left K₀ (M+1)).trans hy)
  obtain ⟨eh, bh⟩ := nine_tail_split (d := h) (p := H) hR hM hK.le hc hC hch hH
    (fun y hy => by linarith only [hfull y hy, abs_nonneg (j y), abs_nonneg (D y)])
  obtain ⟨ej, bj⟩ := nine_tail_split (d := j) (p := D) hR hM hK.le hc hC hcj hD
    (fun y hy => by linarith only [hfull y hy, abs_nonneg (h y), abs_nonneg (H y)])
  refine ⟨hMR, eh, ej, hsmall, ?_⟩
  refine (add_le_add bh bj).trans ?_
  change _ ≤ R * (B * (1 + K) * Real.exp (-c * K))
  unfold B
  exact le_of_eq (by ring)

end GiantVortex.Internal
end
