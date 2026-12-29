module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.ExteriorBesselScaledModes
import GiantVortex.ModifiedBesselKBounds
import GiantVortex.RadialLinearBarrier
import GiantVortex.RadialMagneticMonotonicity
import GiantVortex.RadialScalarCapBound
import GiantVortex.ScalarDriftMaximumPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialStatic
open ModifiedBessel

private noncomputable def magneticBarrier (A u : ℝ) : ℝ :=
  A * (u * ∫ t in Ioi (0 : ℝ),
    Real.cosh t * Real.exp (-((1 / 2) * u) * Real.cosh t))

private theorem magneticBarrier_eq (A : ℝ) {u : ℝ} (hu : 0 < u) :
    magneticBarrier A u = A * k1 ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩ :=
  congrArg (A * ·) (k1_eq_mul_integral ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩).symm

private theorem magneticBarrier_pos {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    0 < magneticBarrier A u :=
  (magneticBarrier_eq A hu).symm ▸ mul_pos hA (mul_pos hu (K_pos 1 _))

private theorem magneticBarrier_deriv (A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (magneticBarrier A)
      (A * (-(1 / 2) * u * k0 ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩)) u :=
  (hasDerivAt_integral_k1 ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩).const_mul A

private theorem magneticBarrier_ode (A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (magneticBarrier A))
      (u⁻¹ * deriv (magneticBarrier A) u + (1 / 2) ^ 2 * magneticBarrier A u) u :=
  let w : ℝ → ℝ := fun z => z * ∫ t in Ioi (0 : ℝ),
    Real.cosh t * Real.exp (-((1 / 2) * z) * Real.cosh t)
  have he : deriv (magneticBarrier A) = fun z => A * deriv w z := deriv_const_mul_field' A
  have hd : HasDerivAt (deriv w) ((1 / u) * deriv w u + (1 / 2) ^ 2 * w u) u :=
    hasDerivAt_deriv_scaled_k1 ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩
  have hdA : HasDerivAt (fun z => A * deriv w z)
      (u⁻¹ * (A * deriv w u) + (1 / 2) ^ 2 * (A * w u)) u :=
    (hd.const_mul A).congr_deriv (by ring)
  by rw [he]; exact hdA

private theorem magneticBarrier_flux (A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun z => z⁻¹ * deriv (magneticBarrier A) z)
      ((1 / 2) ^ 2 * magneticBarrier A u / u) u :=
  (((hasDerivAt_id' u).inv hu.ne').fun_mul (magneticBarrier_ode A hu)).congr_deriv
    (by simp only [Pi.inv_apply]; field_simp; ring)

private theorem absorb_bessel_factor {A D u : ℝ} (hA : 0 < A) (hD : 0 < D) (hu : 2 ≤ u) :
    5 * A * u * (D * Real.exp (-(1 / 2 * u)) / Real.sqrt (1 / 2 * u)) ≤
      20 * A * D * Real.exp (-(1 / 4) * u) :=
  have hu' : 1 ≤ 1 / 2 * u := by linarith only [hu]
  have hs : 0 < Real.sqrt (1 / 2 * u) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hu')
  have he : Real.sqrt (1 / 2 * u) ≤ 2 * Real.exp (1 / 4 * u) :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hu')).trans
      (by linarith only [Real.add_one_le_exp (1 / 4 * u)])
  calc
    _ = (10 * A * D * Real.exp (-(1 / 2 * u))) * Real.sqrt (1 / 2 * u) := by
      field_simp
      rw [Real.sq_sqrt (by linarith only [hu] : 0 ≤ u / 2)]
      ring
    _ ≤ (10 * A * D * Real.exp (-(1 / 2 * u))) * (2 * Real.exp (1 / 4 * u)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 20 * A * D * Real.exp (-(1 / 4) * u) := by
      rw [show -(1 / 4) * u = -(1 / 2 * u) + 1 / 4 * u by ring, Real.exp_add]
      ring

private theorem magneticBarrier_bound {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ici (2 : ℝ),
      magneticBarrier A u + 8 * |deriv (magneticBarrier A) u| ≤
        C * Real.exp (-(1 / 4) * u) := by
  obtain ⟨D, hD, hK⟩ := exists_K_zero_one_first_bounds
  refine ⟨20 * A * D, by positivity, ?_⟩
  intro u hu
  have hu' : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu
  let x : Ioi (0 : ℝ) := ⟨1 / 2 * u, mul_pos (by norm_num) hu'⟩
  obtain ⟨h0, h1, _⟩ := hK x (by change 1 ≤ 1 / 2 * u; linarith only [show 2 ≤ u from hu])
  rw [magneticBarrier_eq A hu', (magneticBarrier_deriv A hu').deriv]
  change A * (u * K 1 x) + 8 * |A * (-(1 / 2) * u * K 0 x)| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hA, abs_of_pos hu',
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  apply le_trans _ (absorb_bessel_factor hA hD hu)
  have hc := mul_pos hA hu'
  change _ ≤ 5 * A * u * (D * Real.exp (-(x : ℝ)) / Real.sqrt x)
  linarith only [mul_le_mul_of_nonneg_left h0 hc.le,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hc.le]

private theorem magneticBarrier_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (magneticBarrier A) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := magneticBarrier_bound hA
  have hexp : Tendsto (fun u : ℝ => Real.exp (-(1 / 4) * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hexp.const_mul C)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (magneticBarrier_pos hA (by linarith only [hu] : 0 < u))]
  exact (le_add_of_nonneg_right (by positivity)).trans (hC u hu)

private theorem magnetic_comparison {φ a : ℝ → ℝ} {A ρ : ℝ}
    (hA : 0 < A) (hρ : 0 < ρ) (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (haInf : Tendsto a atTop (𝓝 0)) (hleft : a ρ ≤ magneticBarrier A ρ)
    (hφ : ∀ u ∈ Ici ρ, 1 / 2 ≤ φ u)
    (heq : ∀ u ∈ Ioi (0 : ℝ), deriv (deriv a) u - u⁻¹ * deriv a u = 2 * a u * φ u ^ 2) :
    ∀ u ∈ Ici ρ, a u ≤ magneticBarrier A u := by
  let B := magneticBarrier A
  have hdB (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ B u :=
    (magneticBarrier_deriv A hu).differentiableAt
  have hcont : ContinuousOn (fun u => a u - B u) (Ici ρ) :=
    (ha.continuousOn.mono (fun _ hu => hρ.trans_le hu)).sub
      (fun u hu => (hdB u (hρ.trans_le hu)).continuousAt.continuousWithinAt)
  have hlim : Tendsto (fun u => a u - B u) atTop (𝓝 0) := by
    simpa only [sub_zero] using haInf.sub (magneticBarrier_tendsto hA)
  have hV (u : ℝ) (hu : u ∈ Ioi ρ) : (1 / 2 : ℝ) ^ 2 ≤ 2 * φ u ^ 2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) (hφ u hu.le) 2]
  have hop (u : ℝ) (hu : u ∈ Ioi ρ) :
      0 ≤ deriv (deriv (fun z => a z - B z)) u +
        (-u⁻¹) * deriv (fun z => a z - B z) u - 2 * φ u ^ 2 * (a u - B u) := by
    have hu' := hρ.trans hu
    have hddB : HasDerivAt (deriv B) (u⁻¹ * deriv B u + (1 / 2) ^ 2 * B u) u :=
      magneticBarrier_ode A hu'
    rw [RadialOrigin.second_deriv_sub_on_positive ha hdB hu' hddB.differentiableAt,
      hddB.deriv, deriv_fun_sub
        ((ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hu'))
        (hdB u hu')]
    have hB : 0 < B u := magneticBarrier_pos hA hu'
    linarith only [heq u hu', mul_le_mul_of_nonneg_right (hV u hu) hB.le]
  exact fun u hu => sub_nonpos.mp
    (scalar_drift_maximum_principle_atTop (p := fun z => -z⁻¹) (V := fun z => 2 * φ z ^ 2)
      hcont (sub_nonpos.mpr hleft) hlim
      (fun z hz => lt_of_lt_of_le (by norm_num) (hV z hz)) hop u hu)

/-- If 8B − a had positive derivative anywhere on the ray, its increasing
weighted derivative would force it to increase despite its zero limit. -/
private theorem magnetic_deriv_comparison {φ a : ℝ → ℝ} {A ρ : ℝ}
    (hA : 0 < A) (hρ : 0 < ρ) (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (haInf : Tendsto a atTop (𝓝 0)) (ha0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ a u)
    (hφ : ∀ u ∈ Ici ρ, 1 / 2 ≤ φ u) (hcap : ∀ u ∈ Ioi (0 : ℝ), φ u ≤ 1)
    (hb : ∀ u ∈ Ici ρ, a u ≤ magneticBarrier A u)
    (hflux : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun z => z⁻¹ * deriv a z) (2 * a u * φ u ^ 2 / u) u) :
    ∀ u ∈ Ici ρ, 8 * deriv (magneticBarrier A) u ≤ deriv a u := by
  let B := magneticBarrier A
  let G := fun z : ℝ => 8 * (z⁻¹ * deriv B z) - z⁻¹ * deriv a z
  have hdG (u : ℝ) (hu : 0 < u) :
      HasDerivAt G (8 * ((1 / 2) ^ 2 * B u / u) - 2 * a u * φ u ^ 2 / u) u :=
    ((magneticBarrier_flux A hu).const_mul 8).fun_sub (hflux u hu)
  have hg (u : ℝ) (hu : u ∈ Ici ρ) : 0 ≤ deriv G u := by
    have hu' := hρ.trans_le hu
    have hφ0 : 0 ≤ φ u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hφ u hu)
    have hφ2 : φ u ^ 2 ≤ 1 := pow_le_one₀ hφ0 (hcap u hu')
    have hB : a u * φ u ^ 2 ≤ B u :=
      (mul_le_of_le_one_right (ha0 u hu') hφ2).trans (hb u hu)
    rw [(hdG u hu').deriv]
    have hdiff := mul_nonneg (sub_nonneg.mpr hB) (inv_nonneg.mpr hu'.le)
    simp only [div_eq_mul_inv]
    linarith only [hdiff]
  have hmono : MonotoneOn G (Ici ρ) :=
    monotoneOn_of_deriv_nonneg (convex_Ici ρ)
      (fun z hz => (hdG z (hρ.trans_le hz)).continuousAt.continuousWithinAt)
      (fun z hz =>
        (hdG z (hρ.trans_le (interior_subset hz))).differentiableAt.differentiableWithinAt)
      (fun z hz => hg z (interior_subset hz))
  let H := fun z => 8 * B z - a z
  have hdH (z : ℝ) (hz : 0 < z) : HasDerivAt H (8 * deriv B z - deriv a z) z :=
    (((magneticBarrier_deriv A hz).differentiableAt.hasDerivAt).const_mul 8).fun_sub
      ((ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have hlim : Tendsto H atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((magneticBarrier_tendsto hA).const_mul 8).sub haInf
  intro u hu
  by_contra h
  have hpos : 0 < G u := by
    dsimp only [G, B]
    rw [mul_left_comm, ← mul_sub]
    exact mul_pos (inv_pos.mpr (hρ.trans_le hu)) (sub_pos.mpr (lt_of_not_ge h))
  have hinc : StrictMonoOn H (Ici u) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici u)
      (fun z hz => (hdH z ((hρ.trans_le hu).trans_le hz)).continuousAt.continuousWithinAt)
    intro z hz
    have huz : u ≤ z := interior_subset hz
    have hz' := (hρ.trans_le hu).trans_le huz
    have hp : 0 < G z := hpos.trans_le (hmono hu (le_trans hu huz) huz)
    dsimp only [G] at hp
    rw [mul_left_comm, ← mul_sub] at hp
    rw [(hdH z hz').deriv]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hz')).mp hp
  have hle : H u ≤ 0 := ge_of_tendsto hlim
    ((eventually_ge_atTop u).mono fun z hz => hinc.monotoneOn le_rfl hz hz)
  dsimp only [H, B] at hle
  linarith only [hle, hb u hu, magneticBarrier_pos hA (hρ.trans_le hu)]

/-- Magnetic part of the static radial tail estimate, for each fixed minimizer. -/
theorem magnetic_decay_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ μ C ρ : ℝ, 0 < μ ∧ 0 < C ∧ 1 ≤ ρ ∧
      ∀ u ∈ Ici ρ, |U.2 u| + |deriv U.2 u| ≤ C * Real.exp (-μ * u) := by
  obtain ⟨_, ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hflux := (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).2
  obtain ⟨_, hg, _, ha1⟩ := RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have ha0 (u : ℝ) (hu : 0 < u) := (hU.2.2.2.1 u hu).2
  have hφInf : Tendsto U.1 atTop (𝓝 1) := hU.2.2.2.2.2.2.1
  have haInf : Tendsto U.2 atTop (𝓝 0) := hU.2.2.2.2.2.2.2.1
  obtain ⟨ρ, hray⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 : ℝ)).and
    (hφInf.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)))
  have hρ2 := (hray ρ le_rfl).1
  have hρ : 0 < ρ := by linarith only [hρ2]
  have hφ (u : ℝ) (hu : u ∈ Ici ρ) : 1 / 2 ≤ U.1 u := (hray u hu).2.le
  let A := (magneticBarrier 1 ρ)⁻¹
  have hpos := magneticBarrier_pos zero_lt_one hρ
  have hA : 0 < A := inv_pos.mpr hpos
  have hleft : U.2 ρ ≤ magneticBarrier A ρ := by
    refine (ha1 ρ hρ).trans (le_of_eq ?_)
    simpa only [A, magneticBarrier, one_mul] using (inv_mul_cancel₀ hpos.ne').symm
  have hb := magnetic_comparison hA hρ ha haInf hleft hφ (fun u hu => (heq u hu).2)
  have hd := magnetic_deriv_comparison hA hρ ha haInf ha0 hφ hcap hb hflux
  obtain ⟨C, hC, hbound⟩ := magneticBarrier_bound hA
  refine ⟨1 / 4, C, ρ, by norm_num, hC, by linarith only [hρ2], ?_⟩
  intro u hu
  have hu' := hρ.trans_le hu
  have hd0 : deriv U.2 u ≤ 0 :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr hu')).mp (by simpa only [mul_zero] using hg u hu')
  rw [abs_of_nonneg (ha0 u hu'), abs_of_nonpos hd0]
  refine (add_le_add (hb u hu) ?_).trans (hbound u (hρ2.trans hu))
  linarith only [hd u hu, neg_le_abs (deriv (magneticBarrier A) u)]

end GiantVortex.RadialStatic
end
