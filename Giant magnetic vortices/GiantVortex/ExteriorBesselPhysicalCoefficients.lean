module

public import GiantVortex.ExteriorBesselPhysicalSources
public import GiantVortex.ExteriorBesselScaledModes
public import GiantVortex.ExteriorBesselModeTails
public import GiantVortex.WronskianCoordinates
public import GiantVortex.RadialSharpExteriorDecay
public import GiantVortex.RadialTranslatedEquations
import GiantVortex.ExteriorBesselPhysicalSigns
import GiantVortex.RadialScalarMonotonicityOfMinimum
import GiantVortex.MagneticHalfLineCalculus
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Actual physical normalized radial equations and Wronskian coefficients.
No sharp weighted realization or coefficient existence is an input. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialExterior

/-- The full minimizer produces the actual translated normalized radial equations. -/
theorem physical_translated_equations {n : ℕ} {β R y : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hy : 0 < R + y) :
    let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
    let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
    ContDiffAt ℝ 2 G y ∧ ContDiffAt ℝ 2 H y ∧
      deriv (deriv G) y = (-1 / (R + y)) * deriv G y +
        (2 + 1 / (R + y) ^ 2) * G y + (-4 * G y * H y + 2 * G y * H y ^ 2) ∧
      deriv (deriv H) y = (-1 / (R + y)) * deriv H y + 2 * β * H y +
        (-(G y ^ 2 - G y ^ 2 * H y + 3 * β * H y ^ 2 - β * H y ^ 3)) := by
  intro G H
  obtain ⟨hG, hH, heq⟩ := exterior_classical_equations hn hU hmin
  refine ⟨RadialTranslationCalculus.contDiffAt_translate hG hy,
    RadialTranslationCalculus.contDiffAt_translate hH hy, ?_, ?_⟩
  · have hg := (heq (R + y) hy).1
    rw [← RadialTranslationCalculus.deriv_deriv_translate hG hy,
      ← RadialTranslationCalculus.deriv_translate hG hy] at hg
    change deriv (deriv G) y + (R + y)⁻¹ * deriv G y =
      ((R + y)⁻¹ ^ 2 + 2 * U.1 (R + y) ^ 2) * G y at hg
    dsimp only [H]
    simp only [one_div, ← inv_pow]
    linear_combination hg
  · have hh := (heq (R + y) hy).2
    rw [← RadialTranslationCalculus.deriv_deriv_translate hH hy,
      ← RadialTranslationCalculus.deriv_translate hH hy] at hh
    change deriv (deriv H) y + (R + y)⁻¹ * deriv H y =
      β * U.1 (R + y) * (1 + U.1 (R + y)) * H y - G y ^ 2 * U.1 (R + y) at hh
    dsimp only [H] at hh ⊢
    linear_combination hh

private theorem hasDerivAt_radial_coordinate {f g : ℝ → ℝ} {R y Q F : ℝ}
    (hy : 0 < R + y) (hf : ContDiffAt ℝ 2 f y)
    (hfode : deriv (deriv f) y = (-1 / (R + y)) * deriv f y + Q * f y + F)
    (hg : DifferentiableAt ℝ g y)
    (hgode : HasDerivAt (deriv g)
      ((-1 / (R + y)) * deriv g y + Q * g y) y) :
    HasDerivAt (fun t => (R + t) * (f t * deriv g t - deriv f t * g t))
      (-(R + y) * F * g y) y := by
  have hf0 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf1 := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt.congr_deriv hfode
  have hw : HasDerivAt (fun t : ℝ => 1 / (R + t))
      ((-1 / (R + y)) * (1 / (R + y))) y := by
    convert (hasDerivAt_const y (1 : ℝ)).div
      ((hasDerivAt_id y).const_add R) hy.ne' using 1
    · rfl
    · dsimp only [id_eq]
      field_simp [hy.ne']
      ring
  have hd := (WronskianCoordinates.hasDerivWithinAt_coefficient
    (D := univ) hf0.hasDerivWithinAt hf1.hasDerivWithinAt
    hg.hasDerivAt.hasDerivWithinAt hgode.hasDerivWithinAt
    hw.hasDerivWithinAt (one_div_ne_zero hy.ne')).hasDerivAt univ_mem
  convert hd using 1
  · funext t
    simp only [div_div_eq_mul_div, div_one]
    ring
  · simp only [div_div_eq_mul_div, div_one]
    ring

/-- The actual physical normalized coordinates have the printed forcing derivatives. -/
theorem physical_coefficient_derivatives {n : ℕ} (β : Ioo (0 : ℝ) 4) {R y : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hy : 0 < R + y) :
    let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
    let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
    let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * (R + t))
    let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * (R + t))
    HasDerivAt (fun t => (R + t) * (G t * deriv g1 t - deriv G t * g1 t))
      (-(R + y) * (-4 * G y * H y + 2 * G y * H y ^ 2) * g1 y) y ∧
    HasDerivAt (fun t => (R + t) * (H t * deriv g0 t - deriv H t * g0 t))
      (-(R + y) * (-(G y ^ 2 - G y ^ 2 * H y + 3 * (β : ℝ) * H y ^ 2 -
        (β : ℝ) * H y ^ 3)) * g0 y) y := by
  intro G H g1 g0
  obtain ⟨hG, hH, heG, heH⟩ := physical_translated_equations hn hU hmin hy
  have hshift : HasDerivAt (fun t : ℝ => R + t) 1 y :=
    (hasDerivAt_id y).const_add R
  have h1 := (ModifiedBessel.hasDerivAt_normalized_i1 exteriorMagneticRate
    ⟨R + y, hy⟩).comp y hshift
  have h0 := (ModifiedBessel.hasDerivAt_i0 (exteriorScalarRate β)
    ⟨R + y, hy⟩).comp y hshift
  have h11 : HasDerivAt (deriv g1)
      ((-1 / (R + y)) * deriv g1 y + (2 + 1 / (R + y) ^ 2) * g1 y) y := by
    have hdg : deriv g1 = fun t =>
        deriv (fun z => ModifiedBessel.I 1 (Real.sqrt 2 * z)) (R + t) :=
      funext (fun t => deriv_comp_const_add
        (fun z : ℝ => ModifiedBessel.I 1 (Real.sqrt 2 * z)) R t)
    have hb : HasDerivAt (deriv (fun z : ℝ => ModifiedBessel.I 1 (Real.sqrt 2 * z)))
        ((-1 / (R + y)) * deriv (fun z => ModifiedBessel.I 1 (Real.sqrt 2 * z))
          (R + y) + (2 + 1 / (R + y) ^ 2) * g1 y) (R + y) := by
      simpa only [g1, exteriorMagneticRate,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
        ModifiedBessel.hasDerivAt_deriv_normalized_i1 exteriorMagneticRate ⟨R + y, hy⟩
    rw [hdg]
    simpa only [mul_one, Function.comp_def] using hb.comp y hshift
  have h00 : HasDerivAt (deriv g0)
      ((-1 / (R + y)) * deriv g0 y + (2 * (β : ℝ)) * g0 y) y := by
    have hdg : deriv g0 = fun t =>
        deriv (fun z => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * z)) (R + t) :=
      funext (fun t => deriv_comp_const_add
        (fun z : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * z)) R t)
    have hb : HasDerivAt
        (deriv (fun z : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * z)))
        ((-1 / (R + y)) * deriv (fun z => ModifiedBessel.I 0
          (Real.sqrt (2 * (β : ℝ)) * z)) (R + y) + (2 * (β : ℝ)) * g0 y) (R + y) := by
      simpa only [g0, exteriorScalarRate,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (β : ℝ) from
          mul_nonneg (by norm_num) β.property.1.le)] using
        ModifiedBessel.hasDerivAt_deriv_scaled_i0 (exteriorScalarRate β) ⟨R + y, hy⟩
    rw [hdg]
    simpa only [mul_one, Function.comp_def] using hb.comp y hshift
  exact ⟨hasDerivAt_radial_coordinate hy hG heG h1.differentiableAt h11,
    hasDerivAt_radial_coordinate hy hH heH h0.differentiableAt h00⟩

/-- The normalized magnetic coordinate is exactly n times the printed raw one. -/
theorem physical_magnetic_coordinate_eq_raw {n : ℕ} {β R y : ℝ}
    (q : Ioi (0 : ℝ)) {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hy : 0 < R + y) :
    let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
    let g : ℝ → ℝ := fun t => ModifiedBessel.I 1 ((q : ℝ) * (R + t))
    (R + y) * (G y * deriv g y - deriv G y * g y) =
      (n : ℝ) * ((U.2 (R + y) *
        deriv (fun u : ℝ => u * ModifiedBessel.I 1 ((q : ℝ) * u)) (R + y) -
        deriv U.2 (R + y) * ((R + y) * ModifiedBessel.I 1 ((q : ℝ) * (R + y)))) /
          (R + y)) := by
  intro G g
  obtain ⟨_, ha, _⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  dsimp only [G, g]
  rw [deriv_comp_const_add (fun z : ℝ => ModifiedBessel.I 1 ((q : ℝ) * z)) R y,
    RadialTranslationCalculus.deriv_weighted_translate ha hy,
    (ModifiedBessel.hasDerivAt_normalized_i1 q ⟨R + y, hy⟩).deriv,
    (ModifiedBessel.hasDerivAt_i1 q ⟨R + y, hy⟩).deriv]
  field_simp [hy.ne']
  ring

/-- An absolutely integrable actual derivative gives its explicit finite tail limit. -/
theorem coefficient_tendsto_of_integrable_derivative {K : ℝ} {C d : ℝ → ℝ}
    (hd : ∀ t ∈ Ici K, HasDerivAt C (d t) t)
    (hc : ContinuousOn d (Ici K)) (hi : IntegrableOn d (Ici K)) :
    Tendsto C atTop (𝓝 (C K + ∫ t in Ici K, d t)) := by
  have hz : ∀ t ∈ Ici K, HasDerivWithinAt
      (fun x => C x + ∫ s in Ici x, d s) 0 (Ici K) t := fun t ht =>
    (((hd t ht).hasDerivWithinAt).add
      (MagneticHalfLine.tail_hasDerivWithinAt hc hi ht)).congr_deriv (add_neg_cancel _)
  have heq (t : ℝ) (ht : t ∈ Ici K) :
      C t + ∫ s in Ici t, d s = C K + ∫ s in Ici K, d s := by
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ : ℝ => (0 : ℝ)) (C := 0) hz
      (fun _ _ => by simp only [norm_zero, le_rfl]) (convex_Ici K) (le_refl K) ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hb))
  have htail : Tendsto (fun t : ℝ => ∫ s in Ici t, d s) atTop (𝓝 0) := by
    simpa only [id_eq] using tendsto_integral_Ici_zero (f := d) tendsto_id
  have hl : Tendsto (fun t : ℝ => (C K + ∫ s in Ici K, d s) - ∫ s in Ici t, d s)
      atTop (𝓝 (C K + ∫ s in Ici K, d s)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  apply hl.congr'
  filter_upwards [eventually_ge_atTop K] with t ht
  linarith only [heq t ht]

/-- The actual physical coordinates are positive and both normalized forcings
are negative at every positive radius, before any sharp weighted realization. -/
theorem physical_coefficient_signs {n : ℕ} (β : Ioo (0 : ℝ) 4) {R y : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hy : 0 < R + y) :
    let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
    let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
    let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * (R + t))
    let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * (R + t))
    0 < (R + y) * (G y * deriv g1 y - deriv G y * g1 y) ∧
      0 < (R + y) * (H y * deriv g0 y - deriv H y * g0 y) ∧
      -4 * G y * H y + 2 * G y * H y ^ 2 < 0 ∧
      -(G y ^ 2 - G y ^ 2 * H y + 3 * (β : ℝ) * H y ^ 2 - (β : ℝ) * H y ^ 3) < 0 := by
  intro G H g1 g0
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast ((by decide : 0 < 2).trans_le hn)
  obtain ⟨ha, hH, hphi, _, _⟩ := physical_values_strict_signs hn β.property.1 hU hmin hy
  have hHd : deriv H y ≤ 0 := by
    dsimp only [H]
    rw [deriv_const_sub, deriv_comp_const_add U.1 R y]
    exact neg_nonpos.mpr (RadialScalarTurn.scalar_deriv_nonneg_of_minimum
      hn1 β.property.1 hU hmin (R + y) hy)
  have had : deriv U.2 (R + y) ≤ 0 :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr hy)).mp (by simpa only [mul_zero] using
      (RadialMagnetic.magnetic_monotonicity_of_minimum hn1 hU hmin).2.1 (R + y) hy)
  have hg1 := ModifiedBessel.growing_modes_pos exteriorMagneticRate ⟨R + y, hy⟩
  have hg0 := ModifiedBessel.growing_modes_pos (exteriorScalarRate β) ⟨R + y, hy⟩
  have hg0d : 0 < deriv g0 y := by
    rw [show deriv g0 y = deriv (fun z : ℝ => ModifiedBessel.I 0
      (Real.sqrt (2 * (β : ℝ)) * z)) (R + y) from
        deriv_comp_const_add (fun z : ℝ => ModifiedBessel.I 0
          (Real.sqrt (2 * (β : ℝ)) * z)) R y]
    exact hg0.2.2.2
  have hG : 0 < G y := mul_pos (div_pos hnpos hy) ha
  have hHle : H y ≤ 1 := sub_le_self 1 hphi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnormalized : (R + y) * (G y * deriv g1 y - deriv G y * g1 y) =
        (n : ℝ) * ((U.2 (R + y) * deriv (fun u : ℝ =>
          u * ModifiedBessel.I 1 ((exteriorMagneticRate : ℝ) * u)) (R + y) -
          deriv U.2 (R + y) * ((R + y) * ModifiedBessel.I 1
            ((exteriorMagneticRate : ℝ) * (R + y)))) / (R + y)) := by
      simpa only [G, g1, exteriorMagneticRate] using
        physical_magnetic_coordinate_eq_raw exteriorMagneticRate hn1 hU hmin hy
    rw [hnormalized]
    exact mul_pos hnpos (div_pos (sub_pos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg had hg1.1.le).trans_lt
        (mul_pos ha hg1.2.1))) hy)
  · exact mul_pos hy (sub_pos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg hHd hg0.2.2.1.le).trans_lt (mul_pos hH hg0d)))
  · calc
      _ = -(2 * G y * H y * (2 - H y)) := by ring
      _ < 0 := neg_lt_zero.mpr (mul_pos
        (mul_pos (mul_pos (by norm_num) hG) hH) (by linarith only [hHle]))
  · calc
      _ = -(G y ^ 2 * (1 - H y) + (β : ℝ) * H y ^ 2 * (3 - H y)) := by ring
      _ < 0 := neg_lt_zero.mpr (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hHle))
        (mul_pos (mul_pos β.property.1 (sq_pos_of_pos hH)) (by linarith only [hHle])))

end GiantVortex.RadialExterior
end
