module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
import GiantVortex.RadialMagneticEnergyIdentity
import GiantVortex.PositiveEndpointComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import GiantVortex.RadialMinimizerScalingVirial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import GiantVortex.PlanarEnergyBoundary
import GiantVortex.PlanarEnergyLimits

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.Internal

open RadialMagnetic

-- The origin flux fixes the quadratic coefficient even at degree one.
private theorem nine_radius {n : ℕ} (hn : 1 ≤ n) (β : Ioo (0 : ℝ) 4)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ R : ℝ, 0 < R ∧
      Tendsto (fun u : ℝ => u⁻¹ * deriv U.2 u) (𝓝[>] 0) (𝓝 (-2 / R^2)) ∧
      Tendsto (fun u : ℝ => (1 - U.2 u) / u^2) (𝓝[>] 0) (𝓝 (1 / R^2)) ∧
      (∀ h : 2 ≤ n, R = radialMagneticRadius h β.property.1 hU hmin) := by
  obtain ⟨c, hc, hlim⟩ := exists_negative_weighted_deriv_limit_of_minimum hn hU hmin
  let R := Real.sqrt (-2 / c)
  have hd : 0 < -2 / c := div_pos_of_neg_of_neg (by norm_num) hc
  have hR : 0 < R := Real.sqrt_pos.mpr hd
  have hsq : R ^ 2 = -2 / c := Real.sq_sqrt hd.le
  have he : c = -2 / R ^ 2 := by rw [hsq]; field_simp
  rw [he] at hlim
  refine ⟨R, hR, hlim, ?_, ?_⟩
  · have ha := (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).1
    have hu : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hg := (magnetic_monotonicity_of_minimum hn hU hmin).1
    let g := fun u : ℝ => u⁻¹ * deriv U.2 u
    let F := fun (q u : ℝ) => U.2 u - (1 + q / 2 * u^2)
    have hF (q : ℝ) : Tendsto (F q) (𝓝[>] 0) (𝓝 0) := by
      simpa [F] using hU.2.2.2.2.2.1.sub ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := q / 2)).mul (hu.pow 2)))
    have hdF (q x : ℝ) : ∀ y ∈ Ioc 0 x, HasDerivAt (F q) (y * (g y - q)) y := by
      intro y hy
      convert ((ha.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt.fun_sub
        ((hasDerivAt_const y (1 : ℝ)).fun_add (((hasDerivAt_id' y).pow 2).const_mul (q / 2))) using 1
      dsimp only [g]
      field_simp [hy.1.ne']
      ring_nf
    have hl : Tendsto (fun u => -(g u) / 2) (𝓝[>] 0) (𝓝 (1 / R^2)) := by
      have h := hlim.neg.div_const 2
      rw [show -(-2 / R ^ 2) / 2 = 1 / R ^ 2 by ring_nf] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hh := RadialOrigin.le_limit_of_deriv_nonpos (hdF (g x) x)
        (fun y hy => mul_nonpos_of_nonneg_of_nonpos hy.1.le
          (sub_nonpos.mpr (hg hy.1 hx hy.2))) (hF _) x ⟨hx, le_rfl⟩
      dsimp only [F] at hh
      apply (le_div_iff₀ (pow_pos (show 0 < x from hx) 2)).mpr
      linarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hh := RadialOrigin.limit_le_of_deriv_nonneg (hdF (-2 / R^2) x)
        (fun y hy => mul_nonneg hy.1.le
          (sub_nonneg.mpr (zero_limit_le_of_monotone hg hlim hy.1))) (hF _) x ⟨hx, le_rfl⟩
      dsimp only [F] at hh
      apply (div_le_iff₀ (pow_pos (show 0 < x from hx) 2)).mpr
      rw [show -2 / R^2 / 2 = -(1 / R^2) by ring_nf] at hh
      linarith
  · intro hn2
    let S := radialMagneticRadius hn2 β.property.1 hU hmin
    obtain ⟨hS, hE⟩ := (radialMagneticRadius_characterization hn2 β.property.1 hU hmin S).mpr rfl
    have h := tendsto_nhds_unique hlim
      (weighted_deriv_limit_of_radius hn2 β.property.1 hU hmin hS hE)
    apply (sq_eq_sq₀ hR.le hS.le).mp
    field_simp at h
    linarith

-- The magnetic product calculation only uses the origin flux limit.
private theorem nine_flux_energy {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hflux : Tendsto (fun u : ℝ => u⁻¹ * deriv U.2 u) (𝓝[>] 0) (𝓝 (-2 / R^2))) :
    (∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * deriv U.2 r ^ 2 + (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2) =
      (n : ℝ) ^ 2 / R ^ 2 := by
  obtain ⟨haC, hdg⟩ := RadialVariation.magnetic_regularity_of_minimum hn hU hmin
  obtain ⟨hg, hgnonpos, _⟩ := magnetic_monotonicity_of_minimum hn hU hmin
  let F := fun r : ℝ => (n : ℝ) ^ 2 / 2 * (U.2 r * (r⁻¹ * deriv U.2 r))
  let d := fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * deriv U.2 r ^ 2 +
    (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2
  have hFd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (d x) x := by
    intro x hx
    have hda := ((haC.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    convert (hda.fun_mul (hdg x hx)).const_mul ((n : ℝ) ^ 2 / 2) using 1
    dsimp [d]
    field_simp [ne_of_gt hx]
  obtain ⟨_, _, _, hnonneg, _, ha0, _, haInf, hM, _, hC, _⟩ := hU
  have hFi : IntegrableOn d (Ioi 0) := hM.add hC
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (-(n : ℝ) ^ 2 / R ^ 2)) := by
    convert (tendsto_const_nhds (x := (n : ℝ) ^ 2 / 2)).mul (ha0.mul hflux) using 1
    ring_nf
  have hFInf : Tendsto F atTop (𝓝 0) := by
    have h := product_tendsto_zero_of_negative_bounds (fun x hx => (hnonneg x hx).2)
      (fun x hx => ⟨zero_limit_le_of_monotone hg hflux hx, hgnonpos x hx⟩) haInf
    simpa only [mul_zero] using (tendsto_const_nhds (x := (n : ℝ) ^ 2 / 2)).mul h
  simpa only [zero_sub, neg_div, neg_neg] using
    RadialOrigin.integral_positive_derivative_eq hFd hFi hF0 hFInf

end GiantVortex.Internal
end

public section
open Set MeasureTheory
namespace GiantVortex.Internal

private theorem nine_translate (R : ℝ) {f g : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (heq : ∀ y ∈ Ioi (-R), f (R+y) = g y) :
    IntegrableOn g (Ioi (-R)) ∧ (∫ y in Ioi (-R), g y) = ∫ u in Ioi 0, f u := by
  have hp : (fun y : ℝ => R + y) ⁻¹' Ioi 0 = Ioi (-R) := by
    ext y
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hy <;> linarith
  have hm := measurePreserving_add_left (volume : Measure ℝ) R
  have he := measurableEmbedding_addLeft R
  have hh := (hm.integrableOn_comp_preimage he).mpr hi
  have hv := hm.setIntegral_preimage_emb he f (Ioi 0)
  rw [hp] at hh hv
  refine ⟨hh.congr_fun heq measurableSet_Ioi, ?_⟩
  exact (setIntegral_congr_fun measurableSet_Ioi heq).symm.trans hv

private theorem nine_shift_densities {n : ℕ} (β : Ioo (0 : ℝ) 4)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hn : 1 ≤ n) {R : ℝ}
    (hm : (∫ u in Ioi (0 : ℝ),
      (n : ℝ)^2 / (2 * u) * deriv U.2 u ^ 2 + (n : ℝ)^2 / u * U.2 u ^ 2 * U.1 u ^ 2) =
      (n : ℝ)^2 / R^2) :
    let Φ := fun y => U.1 (R + y)
    let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
    let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
    let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
    IntegrableOn (fun y => (R + y) * h y) (Ioi (-R)) ∧
    IntegrableOn (fun y => (R + y) * j y) (Ioi (-R)) ∧
    radialEnergy n β U = (n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * h y) ∧
    0 = -(n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * j y) := by
  intro Φ Γ h j
  have hv := RadialScalingOrdinary.virial_identity_of_minimum hn β hU hmin
  obtain ⟨_, _, _, _, _, _, _, _, hM, hK, hC, hP⟩ := hU
  obtain ⟨hhi, hh⟩ := nine_translate R (g := fun y => (R + y) * h y) (hK.fun_add hP) (by
    intro y _
    dsimp only [h, Φ]
    rw [deriv_comp_const_add]
    ring)
  obtain ⟨hji, hj⟩ := nine_translate R (g := fun y => (R + y) * j y) (hC.fun_add hP) (by
    intro y hy
    have hu : 0 < R + y := by linarith only [show -R < y from hy]
    dsimp only [j, Γ, Φ]
    field_simp [hu.ne'])
  refine ⟨hhi, hji, ?_, ?_⟩
  · rw [hh]
    unfold radialEnergy
    rw [integral_add ((hM.fun_add hK).fun_add hC) hP, integral_add (hM.fun_add hK) hC,
      integral_add hM hK, integral_add hK hP, ← hm, integral_add hM hC]
    ring
  · rw [hj, integral_add hC hP, neg_div, ← hm, integral_add hM hC, hv]
    ring

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

open PlanarEnergyLocal PlanarEnergyIntegrability PlanarEnergyLimits PlanarEnergyBoundary

-- In the product of the affine error with g′, keep g′ intact and use its
-- global bound. This controls the mixed error at the same Gaussian rate.
private theorem nine_product_gaussian (β : Ioo (0 : ℝ) 4) :
    let g := (interfaceOrbit β).2
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ, y ≤ -1 →
      |g y * deriv g y - (β : ℝ) * y| ≤ C * Real.exp (-c * y ^ 2) := by
  let g := (interfaceOrbit β).2
  let s := Real.sqrt (β : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr β.property.1
  obtain ⟨c, A, hc, hA, hbase⟩ := canonical_left_base_envelope β
  obtain ⟨B, hB, hslow⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1
      (A := A) (c := c) (d := c / 2) hA (by linarith only [hc])
  refine ⟨c / 2, s * B, half_pos hc, mul_pos hs hB, ?_⟩
  intro y hy
  have henv : |g y + s * y| + |deriv g y + s| ≤ A * Real.exp (-c * y ^ 2) := by
    have h := hbase y hy
    rw [canonical_affine_derivative β y] at h
    dsimp only [g, s]
    linarith only [h, abs_nonneg ((interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit β).1 y)]
  have hq : |deriv g y| ≤ s := by
    obtain ⟨_, _, _, _, hlow, hhigh, _⟩ := (interfaceOrbit_characterization β).2.1 y
    exact abs_le.mpr ⟨hlow.le, hhigh.le.trans hs.le⟩
  have hy1 : 1 ≤ |y| := by linarith only [hy, neg_le_abs y]
  have hform : g y * deriv g y - (β : ℝ) * y =
      (g y + s * y) * deriv g y - s * y * (deriv g y + s) := by
    have hsq : s ^ 2 = (β : ℝ) := Real.sq_sqrt β.property.1.le
    calc
      _ = g y * deriv g y - s ^ 2 * y := by rw [hsq]
      _ = _ := by ring
  change |g y * deriv g y - (β : ℝ) * y| ≤ _
  rw [hform]
  calc
    _ ≤ |(g y + s * y) * deriv g y| + |s * y * (deriv g y + s)| :=
      abs_sub _ _
    _ ≤ |g y + s * y| * (s * |y|) + s * |y| * |deriv g y + s| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (hq.trans (le_mul_of_one_le_right hs.le hy1))
          (abs_nonneg _)) _
    _ = s * (|y| * (|g y + s * y| + |deriv g y + s|)) := by ring
    _ ≤ s * (Real.sqrt (1 + y ^ 2) * (A * Real.exp (-c * y ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.abs_le_sqrt (by linarith)) henv
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)) hs.le
    _ = s * (A * Real.sqrt (1 + y ^ 2) ^ 1 * Real.exp (-c * y ^ 2)) := by ring
    _ ≤ s * (B * Real.exp (-(c / 2) * y ^ 2)) :=
      mul_le_mul_of_nonneg_left (hslow y) hs.le
    _ = _ := (mul_assoc _ _ _).symm

private theorem nine_product_limit (β : Ioo (0 : ℝ) 4) :
    let g := (interfaceOrbit β).2
    Tendsto (fun L : ℝ =>
      (1 / 2 : ℝ) * (g (-L) * deriv g (-L)) + ((β : ℝ) / 2) * L) atTop (𝓝 0) := by
  let g := (interfaceOrbit β).2
  obtain ⟨c, C, hc, _, hbound⟩ := nine_product_gaussian β
  have hleft : Tendsto (fun y : ℝ => g y * deriv g y - (β : ℝ) * y) atBot (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y : ℝ => C * Real.exp (-c * y ^ 2))
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      exact hbound y hy
    · exact gaussian_atBot_zero hc C
  have h := (hleft.comp tendsto_neg_atTop_atBot).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  apply h.congr
  intro L
  dsimp only [Function.comp_def, g]
  ring

-- Restoring the constant on the finite interval (-L,0) recovers absolute
-- integrability of each uncentered density on the entire truncated ray.
private theorem nine_centered_truncation {a : ℝ} {F : ℝ → ℝ}
    (h : Integrable (renorm a F)) :
    (∀ L : ℝ, 0 ≤ L → IntegrableOn F (Ioi (-L)) ∧
      (∫ y in Ioi (-L), F y) - a * L = ∫ y in Ioi (-L), renorm a F y) ∧
    Tendsto (fun L : ℝ => (∫ y in Ioi (-L), F y) - a * L)
      atTop (𝓝 (∫ y : ℝ, renorm a F y)) := by
  refine ⟨?_, source_truncation_tendsto_of_integrable_renorm h⟩
  intro L hL
  refine ⟨?_, truncated_integral_sub_background h hL⟩
  have hb : IntegrableOn ((Iio (0 : ℝ)).indicator (fun _ : ℝ => a)) (Ioi (-L)) := by
    apply (integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet).2
    rw [inter_comm, Ioi_inter_Iio]
    exact integrableOn_const measure_Ioo_lt_top.ne
  apply (h.integrableOn.add hb).congr_fun _ measurableSet_Ioi
  intro y _
  exact sub_add_cancel _ _

private theorem nine_cutoff_identities (β : Ioo (0 : ℝ) 4) (L : ℝ) (hL : 0 ≤ L) :
    let f := (interfaceOrbit β).1
    let g := (interfaceOrbit β).2
    let H := fun y => densityH β (f y) (deriv f y)
    let D := fun y => densityJ β (f y) (g y)
    let E := fun y => densityE β (f y) (g y) (deriv f y) (deriv g y)
    (∫ y in Ioi (-L), H y) - ((β : ℝ) / 2) * L =
      ((∫ y in Ioi (-L), E y) - (β : ℝ) * L) +
        ((1 / 2 : ℝ) * (g (-L) * deriv g (-L)) + ((β : ℝ) / 2) * L) ∧
    2 * ((∫ y in Ioi (-L), D y) - ((β : ℝ) / 2) * L) =
      (∫ y in Ioi (-L), E y) - (β : ℝ) * L := by
  intro f g H D E
  let P := fun y => (1 / 2 : ℝ) * (g y * deriv g y)
  obtain ⟨⟨hH, _⟩, ⟨hD, _⟩, hE, _⟩ := canonical_renormalized_integrability β
  have iH : IntegrableOn H (Ioi (-L)) := ((nine_centered_truncation hH).1 L hL).1
  have iD : IntegrableOn D (Ioi (-L)) := ((nine_centered_truncation hD).1 L hL).1
  have iE : IntegrableOn E (Ioi (-L)) := ((nine_centered_truncation hE).1 L hL).1
  constructor
  · have hp (y : ℝ) : HasDerivAt P (E y - H y) y := by
      have hd := (canonical_magnetic_product_hasDerivAt β y).const_mul (1 / 2 : ℝ)
      convert hd using 1
      dsimp only [E, H, f, g, densityE, densityH]
      ring
    have htop : Tendsto P atTop (𝓝 0) := by
      simpa only [mul_zero] using (canonical_right_product_zero β).const_mul (1 / 2 : ℝ)
    -- The improper FTC integrates on (-L,T) first, then lets T tend to infinity.
    have hdiff : (∫ y in Ioi (-L), E y) - (∫ y in Ioi (-L), H y) = 0 - P (-L) := by
      rw [← integral_sub iE iH]
      exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hp y) (iE.sub iH) htop
    dsimp only [P] at hdiff
    linarith only [hdiff]
  · have htwice : (∫ y in Ioi (-L), E y) = 2 * (∫ y in Ioi (-L), D y) := by
      calc
        _ = ∫ y in Ioi (-L), D y + D y := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y _
          exact (canonical_energy_twice_j β y).trans (two_mul (D y))
        _ = _ := by rw [integral_add iD iD, two_mul]
    rw [htwice]
    ring

private theorem nine_planar (β : Ioo (0 : ℝ) 4) :
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let b := (Iio (0 : ℝ)).indicator (fun _ => (β : ℝ) / 2)
      Integrable (fun y => H y - b y) ∧ Integrable (fun y => y * (H y - b y)) ∧
      Integrable (fun y => D y - b y) ∧ Integrable (fun y => y * (D y - b y)) ∧
      (∫ y : ℝ, H y - b y) = surfaceEnergy β ∧
      2 * (∫ y : ℝ, D y - b y) = surfaceEnergy β := by
  obtain ⟨⟨hH, hHy⟩, ⟨hD, hDy⟩, hE, _⟩ := canonical_renormalized_integrability β
  have hElim := (nine_centered_truncation hE).2
  have hmass := ((surfaceEnergy_characterization β).1 _).mp hElim
  rw [hmass] at hElim
  refine ⟨hH, hHy, hD, hDy, ?_, ?_⟩
  · have ht := hElim.add (nine_product_limit β)
    rw [add_zero] at ht
    apply tendsto_nhds_unique_of_eventuallyEq (nine_centered_truncation hH).2 ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (nine_cutoff_identities β L hL).1
  · apply tendsto_nhds_unique_of_eventuallyEq
      ((nine_centered_truncation hD).2.const_mul 2) hElim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (nine_cutoff_identities β L hL).2

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem exact_reduced_densities_v1 :
    ∀ β : Ioo (0 : ℝ) 4,
      (∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          ∃ R : ℝ, 0 < R ∧
            Tendsto (fun u : ℝ => u⁻¹ * deriv U.2 u) (𝓝[>] 0) (𝓝 (-2 / R^2)) ∧
            Tendsto (fun u : ℝ => (1 - U.2 u) / u^2) (𝓝[>] 0) (𝓝 (1 / R^2)) ∧
            (∀ hn : 2 ≤ n, R = radialMagneticRadius hn β.property.1 hU hmin) ∧
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            IntegrableOn (fun y => (R + y) * h y) (Ioi (-R)) ∧
            IntegrableOn (fun y => (R + y) * j y) (Ioi (-R)) ∧
            radialEnergy n β U = (n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * h y) ∧
            0 = -(n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * j y)) ∧
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let b := (Iio (0 : ℝ)).indicator (fun _ => (β : ℝ) / 2)
      Integrable (fun y => H y - b y) ∧ Integrable (fun y => y * (H y - b y)) ∧
      Integrable (fun y => D y - b y) ∧ Integrable (fun y => y * (D y - b y)) ∧
      (∫ y : ℝ, H y - b y) = surfaceEnergy β ∧
      2 * (∫ y : ℝ, D y - b y) = surfaceEnergy β :=
by
  intro β
  refine ⟨?_, nine_planar β⟩
  intro n hn U hU hmin
  obtain ⟨R, hR, hflux, hquad, hcanonical⟩ := nine_radius hn β hU hmin
  refine ⟨R, hR, hflux, hquad, hcanonical, ?_⟩
  exact nine_shift_densities β hU hmin hn (nine_flux_energy hn hU hmin hflux)

end GiantVortex.Internal
end
