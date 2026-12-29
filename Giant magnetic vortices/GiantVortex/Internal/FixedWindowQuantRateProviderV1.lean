module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.EuclideanPairCalculus
import GiantVortex.IntervalH1Classical
import Mathlib.Tactic.FinCases
import GiantVortex.InterfaceJacobiPotential
import GiantVortex.InterfaceNonlinearRemainder
import GiantVortex.IntervalPotentialOperator
import GiantVortex.Frozen.BoundaryResidualV1
import GiantVortex.Frozen.QualitativeBoundaryV1
import GiantVortex.InterfaceWindowNorms
import GiantVortex.InterfaceNonlinearWitnesses
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import GiantVortex.Frozen.InterfaceFiniteWindowEstimateV1
import GiantVortex.Frozen.LeftEndpointResidualV1
import GiantVortex.Frozen.RightEndpointResidualV1
import GiantVortex.InterfaceWindowFrames
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section TenJets
open IntervalH2Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two classical first-order graphs overlap in the same L² component.
Their weak identities and continuous representatives give the full physical jet. -/
private theorem ten_realize {K : ℝ} (hK : 0 < K) {Φ Γ f g : ℝ → ℝ}
    (hΦ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Φ y)
    (hΓ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Γ y)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∃ V : IntervalH2 E (-K) K,
      V.val 0 =ᵐ[volume.restrict (Icc (-K) K)]
        (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
      V.val 1 =ᵐ[volume.restrict (Icc (-K) K)]
        (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
      V.val 2 =ᵐ[volume.restrict (Icc (-K) K)]
        (fun y => WithLp.toLp 2 ![deriv (deriv (fun t => Φ t - f t)) y,
          deriv (deriv (fun t => Γ t - g t)) y]) ∧
      (∀ y : Icc (-K) K, representative (neg_lt_self hK) 0 V y =
        WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
      (∀ y : Icc (-K) K, representative (neg_lt_self hK) 1 V y =
        WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) := by
  have hab := neg_lt_self hK
  let p := fun y => Φ y - f y
  let q := fun y => Γ y - g y
  let u : ℝ → E := fun y => WithLp.toLp 2 ![p y, q y]
  let v : ℝ → E := fun y => WithLp.toLp 2 ![deriv p y, deriv q y]
  let w : ℝ → E := fun y => WithLp.toLp 2 ![deriv (deriv p) y, deriv (deriv q) y]
  have hp (y : ℝ) (hy : y ∈ Icc (-K) K) : ContDiffAt ℝ 2 p y :=
    (hΦ y hy).sub hf.contDiffAt
  have hq (y : ℝ) (hy : y ∈ Icc (-K) K) : ContDiffAt ℝ 2 q y :=
    (hΓ y hy).sub hg.contDiffAt
  have hp' (y : ℝ) (hy : y ∈ Icc (-K) K) : ContDiffAt ℝ 1 (deriv p) y :=
    (hp y hy).derivWithin (by norm_num)
  have hq' (y : ℝ) (hy : y ∈ Icc (-K) K) : ContDiffAt ℝ 1 (deriv q) y :=
    (hq y hy).derivWithin (by norm_num)
  have hu : ContDiffOn ℝ 1 u (Icc (-K) K) := fun y hy =>
    ((EuclideanPair.contDiffAt_pair (hp y hy) (hq y hy)).of_le (by norm_num)).contDiffWithinAt
  have hv : ContDiffOn ℝ 1 v (Icc (-K) K) := fun y hy =>
    (EuclideanPair.contDiffAt_pair (hp' y hy) (hq' y hy)).contDiffWithinAt
  have hw : ContinuousOn w (Icc (-K) K) := fun y hy =>
    (EuclideanPair.contDiffAt_pair
      ((hp' y hy).derivWithin (m := 0) (by norm_num))
      ((hq' y hy).derivWithin (m := 0) (by norm_num))).continuousAt.continuousWithinAt
  have hdu : ∀ y ∈ Icc (-K) K, HasDerivAt u (v y) y := fun y hy =>
    EuclideanPair.hasDerivAt_pair ((hp y hy).differentiableAt (by norm_num)).hasDerivAt
      ((hq y hy).differentiableAt (by norm_num)).hasDerivAt
  have hdv : ∀ y ∈ Icc (-K) K, HasDerivAt v (w y) y := fun y hy =>
    EuclideanPair.hasDerivAt_pair ((hp' y hy).differentiableAt (by norm_num)).hasDerivAt
      ((hq' y hy).differentiableAt (by norm_num)).hasDerivAt
  let z : Jet E (-K) K := WithLp.toLp 2 ![continuousOnToLp hab u hu.continuousOn,
    continuousOnToLp hab v hv.continuousOn, continuousOnToLp hab w hw]
  let V : IntervalH2 E (-K) K := ⟨z, by
    intro i φ hφ hc hs
    fin_cases i
    · exact (IntervalH1Analysis.ofC1 hab u v hu hv.continuousOn hdu).property φ hφ hc hs
    · exact (IntervalH1Analysis.ofC1 hab v w hv hw hdv).property φ hφ hc hs⟩
  have e₀ : V.val 0 =ᵐ[volume.restrict (Icc (-K) K)] u :=
    coeFn_continuousOnToLp hab u hu.continuousOn
  have e₁ : V.val 1 =ᵐ[volume.restrict (Icc (-K) K)] v :=
    coeFn_continuousOnToLp hab v hv.continuousOn
  have he (y : ℝ) (hy : y ∈ Icc (-K) K) :
      v y = WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y] := by
    unfold v p q
    rw [deriv_fun_sub ((hΦ y hy).differentiableAt (by norm_num))
      (hf.differentiable (by norm_num) y),
      deriv_fun_sub ((hΓ y hy).differentiableAt (by norm_num))
        (hg.differentiable (by norm_num) y)]
  have hac {a : ℝ → E} (ha : ContDiffOn ℝ 1 a (Icc (-K) K)) :
      AbsolutelyContinuousOnInterval a (-K) K :=
    (show ContDiffOn ℝ 1 a (uIcc (-K) K) from
      (uIcc_of_le hab.le).symm ▸ ha).absolutelyContinuousOnInterval
  exact ⟨V, e₀, e₁.trans ((ae_restrict_mem measurableSet_Icc).mono he),
    coeFn_continuousOnToLp hab w hw, representative_eq_of_ac hab 0 V (hac hu) e₀,
    fun y => (representative_eq_of_ac hab 1 V (hac hv) e₁ y).trans (he y y.property)⟩

/-- Interior tests on the smaller interval preserve both weak identities.
The three restricted L² norms decrease separately, including for M = 0. -/
private theorem ten_restrict {K M : ℝ} (hM : 0 ≤ M) (hle : M ≤ K)
    (V : IntervalH2 E (-K) K) :
    ∃ W : IntervalH2 E (-M) M,
      W.val 0 =ᵐ[volume.restrict (Icc (-M) M)] V.val 0 ∧
      W.val 1 =ᵐ[volume.restrict (Icc (-M) M)] V.val 1 ∧ ‖W.val‖ ≤ ‖V.val‖ := by
  have hs : Icc (-M) M ⊆ Icc (-K) K :=
    (Icc_subset_Icc_iff (neg_le_self hM)).mpr ⟨neg_le_neg hle, hle⟩
  have hμ := Measure.restrict_mono_set volume hs
  have hm (i : Fin 3) : MemLp (V.val i) 2 (volume.restrict (Icc (-M) M)) :=
    (Lp.memLp (V.val i)).mono_measure hμ
  let z : Jet E (-M) M := WithLp.toLp 2 (fun i => (hm i).toLp (V.val i))
  have he (i : Fin 3) : z i =ᵐ[volume.restrict (Icc (-M) M)] V.val i :=
    (hm i).coeFn_toLp
  have ht (i : Fin 3) {φ : ℝ → ℝ} (hφ : Function.support φ ⊆ Icc (-M) M) :
      (∫ t in Icc (-M) M, φ t • z i t) = ∫ t, φ t • component i V t := by
    rw [integral_test_eq_setIntegral _ hφ]
    exact integral_congr_ae ((he i).mono fun t ht => congrArg (φ t • ·) ht)
  refine ⟨⟨z, ?_⟩, he 0, he 1, ?_⟩
  · intro i φ hφ hc hts
    have hs' := hts.trans Ioo_subset_Icc_self
    rw [ht i.succ ((subset_tsupport φ).trans hs'),
      ht i.castSucc (support_deriv_subset.trans hs')]
    exact weak_identity V i φ hφ hc (hts.trans (Ioo_subset_Ioo (neg_le_neg hle) hle))
  · change ‖z‖ ≤ ‖V.val‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
    change ‖(hm i).toLp (V.val i)‖ ≤ ‖V.val i‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)

end TenJets
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section TenSmall
open IntervalH2Analysis PolynomialRemainderEstimates
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Use the unit ball in the value variable before any control of the second derivative. -/
private theorem ten_small_pointwise (β : Ioo (0 : ℝ) 4) (x : ℝ) (z : E)
    {B δ : ℝ} (hB : 0 ≤ B)
    (hb : bound β ((interfaceOrbit β).1 x) ((interfaceOrbit β).2 x) 1 ≤ B)
    (hδ : δ ≤ 1) (hz : ‖z‖ ≤ δ) :
    ‖interfaceNonlinearRemainder β x z‖ ≤ B * δ :=
  have hz₁ := hz.trans hδ
  have hp := norm_polynomial_sub_le β ((interfaceOrbit β).1 x) ((interfaceOrbit β).2 x)
    z 0 hz₁ (norm_zero.le.trans zero_le_one)
  have h : ‖interfaceNonlinearRemainder β x z‖ ≤
      bound β ((interfaceOrbit β).1 x) ((interfaceOrbit β).2 x) 1 * ‖z‖ * ‖z‖ := by
    simpa only [← InterfaceRemainder.eq_polynomial, InterfaceRemainder.remainder_zero,
      sub_zero, norm_zero, add_zero] using hp
  h.trans (mul_le_mul ((mul_le_mul hb hz₁ (norm_nonneg _) hB).trans_eq (mul_one B))
    hz (norm_nonneg _) hB)

private theorem ten_small_lp {a b : ℝ} (hab : a < b) (f : C(Icc a b, E))
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ x, ‖f x‖ ≤ δ) :
    ‖continuousToLp hab 2 f‖ ≤ ‖continuousToLp (F := E) hab 2‖ * δ :=
  ((continuousToLp hab 2).le_opNorm f).trans
    (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le f hδ).mpr hf) (norm_nonneg _))

private theorem ten_small_component {a b : ℝ} (hab : a < b) (i : Fin 2)
    (V : IntervalH2 E a b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hi : ∀ y, ‖representative hab i V y‖ ≤ δ) :
    ‖component i.castSucc V‖ ≤ ‖continuousToLp (F := E) hab 2‖ * δ :=
  (congrArg norm (continuousToLp_representative hab i V)).symm.le.trans
    (ten_small_lp hab (representative hab i V) hδ hi)

private theorem ten_small_scalar (δ B Q D : ℝ) :
    δ + D * (B * δ) + (|Q| + 1) * (D * δ) + D * δ =
      (1 + D * B + (|Q| + 1) * D + D) * δ := by ring

private theorem ten_small (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ J, ∀ V : IntervalH2 E (-K) K,
      ∀ r : Lp E 2 (volume.restrict (Icc (-K) K)),
        secondOrderOperator (neg_lt_self hK) (InterfacePotential.window β (-K) K) V =
          r + InterfaceRemainder.toLp (neg_lt_self hK) β V →
        ‖r‖ ≤ δ →
        (∀ y : Icc (-K) K, ‖representative (neg_lt_self hK) 0 V y‖ ≤ δ) →
        (∀ y : Icc (-K) K, ‖representative (neg_lt_self hK) 1 V y‖ ≤ δ) →
        ‖V.val‖ ≤ ε :=
  let hab := neg_lt_self hK
  let ⟨B, hB, hb⟩ := InterfaceRemainder.exists_uniform_bound J hJ (-K) K 1
  let ⟨Q, hQ⟩ := InterfacePotential.exists_window_bound J hJ (-K) K
  let D := ‖continuousToLp (F := E) hab 2‖
  let C := 1 + D * B + (|Q| + 1) * D + D
  have hC : 0 < C := by positivity
  let δ := min 1 (ε / C)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hC)
  have hδε : C * δ ≤ ε := (le_div_iff₀' hC).mp (min_le_right _ _)
  ⟨δ, hδ, fun β hβ V r he hr hv hv' =>
    let P := InterfacePotential.window β (-K) K
    have hP : ‖P‖ ≤ |Q| := (hQ ⟨β, hβ⟩).trans (le_abs_self Q)
    have h₀ : ‖component 0 V‖ ≤ D * δ := ten_small_component hab 0 V hδ.le hv
    have h₁ : ‖component 1 V‖ ≤ D * δ := ten_small_component hab 1 V hδ.le hv'
    have hN : ‖InterfaceRemainder.toLp hab β V‖ ≤ D * (B * δ) :=
      ten_small_lp hab (InterfaceRemainder.window hab β V) (mul_nonneg hB.le hδ.le)
        (fun y => ten_small_pointwise β y _ hB.le (hb ⟨β, hβ⟩ y) (min_le_left _ _) (hv y))
    have hA : ‖secondOrderOperator hab P V‖ ≤ δ + D * (B * δ) :=
      (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add hr hN))
    calc
      ‖V.val‖ ≤ ‖secondOrderOperator hab P V‖ + (‖P‖ + 1) * ‖component 0 V‖ +
          ‖component 1 V‖ := norm_le_operator_add_first_order hab P V
      _ ≤ δ + D * (B * δ) + (|Q| + 1) * (D * δ) + D * δ :=
        add_le_add (add_le_add hA (mul_le_mul (add_le_add hP le_rfl) h₀ (norm_nonneg _)
          (add_nonneg (abs_nonneg Q) zero_le_one))) h₁
      _ = C * δ := ten_small_scalar δ B Q D
      _ ≤ ε := hδε⟩

end TenSmall

end GiantVortex.Internal
end

/-! On a common fixed window, the classical difference equation is the
operator identity on the full weak graph. The qualitative cutoff controls
both lower jets, independently of the chosen minimizing pair. -/

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal
open IntervalH2Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Ioo (0 : ℝ) 4

private theorem ten_qual (J : Set P) (hJ : IsCompact J) {K δ : ℝ} (hK : 0 < K) (hd : 0 < δ) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let Φ := fun y => U.1 (R + y)
      let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      ∀ y ∈ Icc (-K) K,
        ‖(WithLp.toLp 2 ![Φ y-f y, Γ y-g y] : E)‖ ≤ δ ∧
        ‖(WithLp.toLp 2 ![deriv Φ y-deriv f y, deriv Γ y-deriv g y] : E)‖ ≤ δ := by
  classical
  by_contra h
  push Not at h
  choose β hβ n hn U hU hmin hbad using fun j : ℕ => h (max 2 j) (le_max_left _ _)
  have hn₂ : ∀ j, 2 ≤ n j := fun j => (le_max_left 2 j).trans (hn j)
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun j => (le_max_right 2 j).trans (hn j)) tendsto_id
  obtain ⟨j,hj⟩ := (qualitative_boundary_convergence.2 J hJ β hβ n hn₂ ht
    U hU hmin K hK.le δ hd).exists
  have pair (a b : ℝ) : ‖(WithLp.toLp 2 ![a,b] : E)‖ ≤ |a| + |b| := by
    refine (PolynomialRemainderEstimates.norm_two_le _).trans ?_
    exact add_le_add (Real.norm_eq_abs a).le (Real.norm_eq_abs b).le
  apply hbad j
  intro R Φ Γ f g y hy
  have hit : |Φ y-f y| + |Γ y-g y| + |deriv Φ y-deriv f y| + |deriv Γ y-deriv g y| < δ :=
    hj y hy
  refine ⟨(pair _ _).trans ?_,(pair _ _).trans ?_⟩
  · exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans hit.le
  · rw [add_assoc (|Φ y-f y| + |Γ y-g y|)] at hit
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hit.le

private theorem ten_radius (J : Set P) (hJ : IsCompact J) {T : ℝ} (hT : 0 ≤ T) :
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

private theorem ten_equation {K : ℝ} (hK : 0 < K) (β : P) (V : IntervalH2 E (-K) K)
    (r : IntervalH1 E (-K) K) (z w b : ℝ → E)
    (h₀ : V.val 0 =ᵐ[volume.restrict (Icc (-K) K)] z)
    (h₂ : V.val 2 =ᵐ[volume.restrict (Icc (-K) K)] w)
    (hr : r.val 0 =ᵐ[volume.restrict (Icc (-K) K)] b)
    (he : ∀ y ∈ Icc (-K) K, w y - interfaceJacobiPotential β y (z y) =
      b y + interfaceNonlinearRemainder β y (z y)) :
    secondOrderOperator (neg_lt_self hK) (InterfacePotential.window β (-K) K) V =
      r.val 0 + InterfaceRemainder.toLp (neg_lt_self hK) β V := by
  apply Lp.ext
  filter_upwards [InterfaceWindow.coeFn_windowOperator (neg_lt_self hK) β V,
    Lp.coeFn_add (r.val 0) (InterfaceRemainder.toLp (neg_lt_self hK) β V),
    InterfaceRemainder.coeFn_toLp_value (neg_lt_self hK) β V,
    h₀,h₂,hr,ae_restrict_mem measurableSet_Icc] with y ha hs hq hz hw hb hy
  rw [ha,hs,Pi.add_apply,hq,hz,hw,hb]
  exact he y hy

end GiantVortex.Internal
end

/-! The two projected endpoint estimates, the finite-window inverse
and the trace bound on precisely the same interval. -/

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal
open IntervalH2Analysis InterfaceWindow
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => EuclideanSpace ℝ (Fin 4)
local notation "P" => Ioo (0 : ℝ) 4

private theorem ten_add {x y u v L R a b r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ L/r+a*u) (hy : y ≤ R/r+b*v) :
    x+y ≤ (L+R)/r+(a+b)*(u+v) := by
  rw [add_div,add_mul,mul_add,mul_add]
  linarith only [hx,hy,mul_nonneg ha hv,mul_nonneg hb hu]

private theorem ten_two (J : Set P) (hJ : IsCompact J) (ho : OrdConnected J) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            let c : ℝ → Z := fun y => WithLp.toLp 2 ![
              Φ y-f y, Γ y-g y, deriv Φ y-deriv f y, deriv Γ y-deriv g y]
            Metric.infDist (c (-K)) (euclideanLeft β K) +
              Metric.infDist (c K) (euclideanRight β K) ≤ C/R + e n * (‖c (-K)‖ + ‖c K‖) := by
  obtain ⟨Kl,hl,bl⟩ := left_endpoint_residual J hJ ho
  obtain ⟨Kr,_,br⟩ := right_endpoint_residual J hJ ho
  refine ⟨max Kl Kr,hl.trans (le_max_left _ _),?_⟩
  intro K hK
  obtain ⟨L,hL,a,ha,ta,Nl,hnl,l⟩ := bl K (max_le_iff.mp hK).1
  obtain ⟨R,hR,b,hb,tb,Nr,_,r⟩ := br K (max_le_iff.mp hK).2
  refine ⟨L+R,add_pos hL hR,fun n => a n+b n,fun n => add_nonneg (ha n) (hb n),
    by simpa only [add_zero] using ta.add tb,max Nl Nr,hnl.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin ρ Φ Γ f g c
  exact ten_add (norm_nonneg _) (norm_nonneg _) (ha n) (hb n)
    (l β hβ n (max_le_iff.mp hn).1 U hU hmin)
    (r β hβ n (max_le_iff.mp hn).2 U hU hmin)

private theorem ten_linear (J : Set P) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, ∃ hK₀ : 0 < K₀, ∀ K : ℝ, ∀ hk : K₀ ≤ K,
      ∃ L T : ℝ, 0 < L ∧ 0 ≤ T ∧ ∀ β ∈ J, ∀ V : IntervalH2 E (-K) K,
        let hab := neg_lt_self (hK₀.trans_le hk)
        let l := euclideanTrace hab ⟨-K,le_rfl,hab.le⟩ V
        let r := euclideanTrace hab ⟨K,hab.le,le_rfl⟩ V
        ‖V.val‖ ≤ L * (‖secondOrderOperator hab (InterfacePotential.window β (-K) K) V‖ +
          (Metric.infDist l (euclideanLeft β K) + Metric.infDist r (euclideanRight β K))) ∧
        ‖l‖ + ‖r‖ ≤ T * ‖V.val‖ := by
  obtain ⟨K₀,hK₀,hl⟩ := interface_finite_window_estimate J hJ
  refine ⟨K₀,hK₀,?_⟩
  intro K hk
  let hab := neg_lt_self (hK₀.trans_le hk)
  let l := euclideanTrace hab ⟨-K,le_rfl,hab.le⟩
  let r := euclideanTrace hab ⟨K,hab.le,le_rfl⟩
  obtain ⟨L,hL,hi⟩ := hl K hk
  refine ⟨L,‖l‖+‖r‖,hL,by positivity,?_⟩
  intro β hβ V
  refine ⟨?_,?_⟩
  · simpa only [← sqrt_integral_literal_residual hab β V, frozen_representative_eq hab V 0,
      frozen_representative_eq hab V 1, euclideanTrace_apply,
      euclideanLeft, euclideanRight, leftData,add_assoc] using hi β hβ V
  · change ‖l V‖ + ‖r V‖ ≤ (‖l‖+‖r‖)*‖V‖
    rw [add_mul]
    exact add_le_add (l.le_opNorm _) (r.le_opNorm _)

end GiantVortex.Internal
end

/-! Absorb each of the two error terms with a quarter of the graph norm. -/

public section
namespace GiantVortex.Internal

private theorem ten_absorb {L A B T : ℝ} (hl : 0 < L) (ha : 0 < A) (ht : 0 ≤ T) :
    ∃ d : ℝ, 0 < d ∧ ∀ {R v e F H t : ℝ}, 0 ≤ v → 0 ≤ e → v ≤ d → e ≤ d →
      v ≤ L * (F+H) → F ≤ A/R + A*v^2 → H ≤ B/R + e*t → t ≤ T*v →
      v ≤ 2*(L*(A+B))/R := by
  let d := (1/4) / (L*(A+T))
  have hd : 0 < d := by unfold d; positivity
  have hb : L*(A+T)*d ≤ 1/4 := (le_div_iff₀' (by positivity : 0 < L*(A+T))).mp le_rfl
  refine ⟨d,hd,?_⟩
  intro R v e F H t hv he hvd hed hi hf hh htr
  have h₁ : L*A*v ≤ 1/4 := (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hl.le) hvd hv
      (by positivity)).trans hb
  have h₂ : L*T*e ≤ 1/4 := (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) hl.le) hed he
      (by positivity)).trans hb
  have hu : v ≤ L*(A+B)/R + (L*A*v)*v + (L*T*e)*v := by
    refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add hf
      (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htr he)))) hl.le).trans_eq ?_)
    ring
  rw [mul_div_assoc]
  linarith only [hu,mul_le_mul_of_nonneg_right h₁ hv,mul_le_mul_of_nonneg_right h₂ hv]

end GiantVortex.Internal
end

/-! Smallness is established before applying the small-ball nonlinear
estimate. Every bound concerns the same minimizing pair. -/

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
open IntervalH2Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Ioo (0 : ℝ) 4

private theorem ten_interior (J : Set P) (hJ : IsCompact J) (ho : OrdConnected J)
    {K : ℝ} (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Φ := fun y => U.1 (R + y)
        let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let f := (interfaceOrbit β).1
        let g := (interfaceOrbit β).2
        ∃ V : IntervalH2 E (-K) K,
          V.val 0 =ᵐ[volume.restrict (Icc (-K) K)]
            (fun y => WithLp.toLp 2 ![Φ y-f y, Γ y-g y]) ∧
          V.val 1 =ᵐ[volume.restrict (Icc (-K) K)]
            (fun y => WithLp.toLp 2 ![deriv Φ y-deriv f y, deriv Γ y-deriv g y]) ∧
          (∀ y : Icc (-K) K, euclideanTrace (neg_lt_self hK) y V = WithLp.toLp 2 ![
            Φ y-f y, Γ y-g y, deriv Φ y-deriv f y, deriv Γ y-deriv g y]) ∧
          ‖V.val‖ ≤ d ∧
          ‖secondOrderOperator (neg_lt_self hK) (InterfacePotential.window β (-K) K) V‖ ≤
            A/R + A*‖V.val‖^2 := by
  obtain ⟨C,hC,N₀,hN₀,hmain,_⟩ := boundary_residual J hJ ho K hK
  obtain ⟨Q,hQ,hquad⟩ := InterfaceRemainder.exists_uniform_quadratic J hJ (neg_lt_self hK)
  refine ⟨C+Q,add_pos hC hQ,?_⟩
  intro d hd
  obtain ⟨δ,hδ,hs⟩ := ten_small J hJ hK (lt_min hd zero_lt_one)
  obtain ⟨N₁,_,hq⟩ := ten_qual J hJ hK hδ
  obtain ⟨N₂,_,hb⟩ := ten_radius J hJ (show 0 ≤ C/δ by positivity)
  refine ⟨max N₀ (max N₁ N₂),hN₀.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨hr₂,hrK,he,r,hr,_,hrr⟩ := hmain β hβ n hn₀ U hU hmin
  have hR : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hr₂
  have hpos : ∀ y ∈ Icc (-K) K, 0 < R + y := by
    intro y hy
    have hu : 2 * K ≤ R := hrK
    linarith only [hu,hK,hy.1]
  obtain ⟨hφ,ha,_⟩ := RadialVariation.classical_equations_of_minimum
    (le_trans (by decide : 1 ≤ 2) (hN₀.trans hn₀)) hU hmin
  have hΦ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Φ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy)
  have hΓ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Γ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy)
  have hc := ((interfaceOrbit_characterization β).1 _).mpr rfl
  obtain ⟨V,h₀,h₁,h₂,hv,hw⟩ := ten_realize hK hΦ hΓ hc.1 hc.2.1
  have eqn := ten_equation hK β V r _ _ _ h₀ h₂ hr he
  have hgeom : ‖r.val 0‖ ≤ C/R := (PiLp.norm_apply_le r.val 0).trans hrr
  have hsmall : ‖r.val 0‖ ≤ δ :=
    hgeom.trans ((div_le_iff₀ hR).mpr ((div_le_iff₀' hδ).mp (hb β hβ n hn₂ U hU hmin)))
  have hj := hq β hβ n hn₁ U hU hmin
  have hvd := hs β hβ V (r.val 0) eqn hsmall
    (fun y => by rw [hv]; exact (hj y y.property).1)
    (fun y => by rw [hw]; exact (hj y y.property).2)
  obtain ⟨hd',hunit⟩ := le_min_iff.mp hvd
  refine ⟨V,h₀,h₁,?_,hd',?_⟩
  · intro y
    rw [euclideanTrace_apply,hv,hw]
    rfl
  · rw [eqn]
    have ht := (hquad ⟨β,hβ⟩ V hunit).2
    exact (norm_add_le _ _).trans (add_le_add
      (hgeom.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ.le) hR.le))
      (ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (sq_nonneg _))))

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem fixed_window_quant_rate_v1 :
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
              ‖V.val‖ ≤ C / R :=
by
  intro J hJ ho M hM
  obtain ⟨Kl,hKl,hl⟩ := ten_linear J hJ
  obtain ⟨Ke,_,he⟩ := ten_two J hJ ho
  let K := max (M+5) (max Kl Ke)
  have hmk : M+4 < K := lt_of_lt_of_le (by linarith : M+4 < M+5) (le_max_left _ _)
  have hle : M ≤ K := by linarith only [hmk]
  have hkl : Kl ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hke : Ke ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := hKl.trans_le hkl
  obtain ⟨L,T,hL,hT,hinv⟩ := hl K hkl
  obtain ⟨B,hB,e,he₀,helim,Ne,hNe,hend⟩ := he K hke
  obtain ⟨A,hA,hint⟩ := ten_interior J hJ ho hK
  obtain ⟨d,hd,habs⟩ := ten_absorb (B := B) hL hA hT
  obtain ⟨Ni,_,hi⟩ := hint d hd
  obtain ⟨Nd,hnd⟩ := eventually_atTop.mp (helim.eventually (gt_mem_nhds hd))
  refine ⟨2*(L*(A+B)),by positivity,max Ne (max Ni Nd),hNe.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g
  obtain ⟨hne,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hni,hnd'⟩ := max_le_iff.mp hn'
  obtain ⟨V,h₀,h₁,hv,hvd,hop⟩ := hi β hβ n hni U hU hmin
  obtain ⟨hlin,htr⟩ := hinv β hβ V
  rw [hv,hv] at hlin htr
  have hlarge : ‖V.val‖ ≤ 2*(L*(A+B))/R :=
    habs (norm_nonneg _) (he₀ n) hvd (hnd n hnd').le hlin hop
      (hend β hβ n hne U hU hmin) htr
  obtain ⟨W,hw₀,hw₁,hw⟩ := ten_restrict hM hle V
  have hμ := Measure.restrict_mono_set volume
    (Icc_subset_Icc (neg_le_neg hle) hle : Icc (-M) M ⊆ Icc (-K) K)
  exact ⟨W,hw₀.trans (h₀.filter_mono (ae_mono hμ)),hw₁.trans (h₁.filter_mono (ae_mono hμ)),
    hw.trans hlarge⟩

end GiantVortex.Internal
end
