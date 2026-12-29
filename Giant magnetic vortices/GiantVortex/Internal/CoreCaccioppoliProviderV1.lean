module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.LogarithmicWindowGeometry
import GiantVortex.RadialMagneticLowerParabola
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GiantVortex.RadialCoreCaccioppoli
import GiantVortex.RadialMinimizerZeroFlux
import GiantVortex.RadialOriginRealization
import GiantVortex.RadialTrialScalarDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GiantVortex.RadialUniformLocalC2
import GiantVortex.InterfaceParameterWindow
import Mathlib.Analysis.Calculus.Deriv.Shift

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section NineCoercivity

/-- Inclusion into the positive parameter space preserves the actual compact interval. -/
private theorem nine_positive_family (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    let ι : Ioo (0 : ℝ) 4 → Ioi (0 : ℝ) := fun β => ⟨β.val, β.property.1⟩
    IsCompact (ι '' J) ∧ OrdConnected (ι '' J) := by
  intro ι
  have hι : Continuous ι := continuous_subtype_val.subtype_mk (fun β => β.property.1)
  refine ⟨hJ.image hι, ordConnected_def.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact ⟨⟨z.val, z.property, hzy.trans_lt y.property.2⟩, hJo.out hx hy ⟨hz.1, hz.2⟩, rfl⟩

/-- The window and the fixed endpoint both fit inside the clearing-out range. -/
private theorem nine_core_window (A L α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ R : ℝ in atTop, 2 < R ∧ (0 < A → 2 * L ≤ A * Real.sqrt (Real.log R)) ∧
      max (2 * L) (A * Real.sqrt (Real.log R)) ≤ R ^ α ∧ R ^ α ≤ R / 2 := by
  let D := max A 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1 / 2) ha).tendsto_div_nhds_zero.const_mul D
  rw [mul_zero] at hsmall
  have hreach : ∀ᶠ R : ℝ in atTop, 0 < A → 2 * L ≤ A * Real.sqrt (Real.log R) := by
    by_cases hA : 0 < A
    · exact (logarithmic_window_eventually A (2 * L) hA).mono fun _ h _ => h.2.1.le
    · exact Eventually.of_forall fun _ h => (hA h).elim
  filter_upwards [hreach, logarithmic_window_eventually D (2 * L) hD,
    hsmall.eventually (gt_mem_nhds zero_lt_one),
    RadialFiniteWeber.eventually_moving_data_window α L 2 ha ha1] with R hr hw hs hp
  have hR : 0 < R := lt_trans (by norm_num) hw.1
  have hbound : D * Real.sqrt (Real.log R) ≤ R ^ α := by
    apply le_of_lt
    apply (div_lt_one (Real.rpow_pos_of_pos hR α)).mp
    simpa only [Real.sqrt_eq_rpow, mul_div_assoc] using hs
  have hA : A * Real.sqrt (Real.log R) ≤ D * Real.sqrt (Real.log R) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact ⟨hw.1, hr, (max_le hw.2.1.le hA).trans hbound, by linarith only [hp.2.2]⟩

/-- The factor two uses the entire lower parabola in the angular coefficient. -/
private theorem nine_core_angular_lower {N R u : ℝ} (hN : 0 ≤ N)
    (hR : 0 < R) (hu : 0 < u) (huR : u ≤ R) :
    2 * N / R ^ 2 * (R - u) ≤ N / u * (1 - u ^ 2 / R ^ 2) := by
  have hratio : 2 ≤ (R + u) / u := (le_div_iff₀ hu).mpr (by linarith only [huR])
  calc
    _ = N / R ^ 2 * (R - u) * 2 := by ring
    _ ≤ N / R ^ 2 * (R - u) * ((R + u) / u) :=
      mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (div_nonneg hN (sq_nonneg _)) (sub_nonneg.mpr huR))
    _ = _ := by
      field_simp
      ring

/-- The explicit surplus in the scalar coefficient is nonnegative once mL ≥ 3. -/
private theorem nine_core_coercive_at {m L G β φ : ℝ}
    (hβ : 0 < β) (hβ4 : β < 4) (hfloor : 3 ≤ m * L) (hG : m * L ≤ G) :
    (1 + G ^ 2) / 2 ≤ G ^ 2 - β * (1 - φ ^ 2) := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hml := h3.trans hfloor
  have hmargin : 4 ≤ (m ^ 2 * L ^ 2 - 1) / 2 := by
    rw [← mul_pow]
    linarith only [(sq_le_sq₀ h3 hml).mpr hfloor]
  have hsq : m ^ 2 * L ^ 2 ≤ G ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ hml (hml.trans hG)).mpr hG
  calc
    _ ≤ (1 + G ^ 2) / 2 + (m ^ 2 * L ^ 2 - 1) / 2 - β := by
      linarith only [hmargin, hβ4]
    _ ≤ _ := by linarith only [hsq, mul_nonneg hβ.le (sq_nonneg φ)]

/-- Square the scalar clearing-out estimate and use η ≥ M/2 on the transition interval. -/
private theorem nine_core_gaussian_square {u R M η d D φ : ℝ}
    (hu : 0 < u) (huR : u ≤ R) (hM : 0 ≤ M) (hη : M / 2 ≤ η)
    (hd : 0 < d) (hφ0 : 0 ≤ φ) (hφ : φ ≤ D * Real.exp (-d * η ^ 2)) :
    u * φ ^ 2 ≤ D ^ 2 * R * Real.exp (-(d / 2) * M ^ 2) := by
  have hhalf : 0 ≤ M / 2 := div_nonneg hM (by norm_num)
  have hsq := (sq_le_sq₀ hhalf (hhalf.trans hη)).mpr hη
  have hexp : Real.exp (-d * η ^ 2) ^ 2 ≤ Real.exp (-(d / 2) * M ^ 2) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hsq hd.le]
  calc
    _ ≤ R * (D * Real.exp (-d * η ^ 2)) ^ 2 :=
      mul_le_mul huR ((sq_le_sq₀ hφ0 (hφ0.trans hφ)).mpr hφ) (sq_nonneg _) (hu.le.trans huR)
    _ = D ^ 2 * R * Real.exp (-d * η ^ 2) ^ 2 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg (sq_nonneg _) (hu.le.trans huR))

private theorem nine_core_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) (α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ c L₀ B : ℝ, 0 < c ∧ 1 ≤ L₀ ∧ 0 < B ∧ ∀ A : ℝ, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let γ := fun u => (n : ℝ) / u * U.2 u
            (∀ u ∈ Ioc 0 (R - L₀),
              (1 + (γ u)^2) / 2 ≤ (γ u)^2 - (β : ℝ) * (1 - (U.1 u)^2)) ∧
            ∀ M : ℝ, 2 * L₀ ≤ M → M ≤ max (2 * L₀) (A * Real.sqrt (Real.log R)) →
              M < R ∧ ∀ u ∈ Icc (R - M) (R - M / 2),
                u * (U.1 u)^2 ≤ B * R * Real.exp (-c * M^2) := by
  let ι : Ioo (0 : ℝ) 4 → Ioi (0 : ℝ) := fun β => ⟨β.val, β.property.1⟩
  let Jplus := ι '' J
  obtain ⟨hJplus, hJplusOrd⟩ := nine_positive_family J hJ hJo
  obtain ⟨βlo, hβlo, hβlo1, hβloJ⟩ := RadialFiniteWeber.moving_data_coupling_lower J hJ
  let m := Real.sqrt βlo / 2
  have hm : 0 < m := half_pos (Real.sqrt_pos.mpr hβlo)
  obtain ⟨Nc, hNc, hcoarse⟩ := coarse_radius_localization Jplus hJplus hJplusOrd m hm
  obtain ⟨Lg, _, d, hd, D, hD, hcore⟩ := core_clearing_out Jplus hJplus hJplusOrd
  let L₀ := max 1 (max Lg (3 / m))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hLg : Lg ≤ L₀ := le_max_of_le_right (le_max_left _ _)
  have hLm : 3 / m ≤ L₀ := le_max_of_le_right (le_max_right _ _)
  have hfloor : 3 ≤ m * L₀ := (div_le_iff₀' hm).mp hLm
  refine ⟨d / 2, L₀, D ^ 2, half_pos hd, hL₀, sq_pos_of_pos hD, ?_⟩
  intro A
  obtain ⟨Ng, _, hclear⟩ := hcore ⟨α, ha, ha1⟩
  obtain ⟨Nr, _, hwindow⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (nine_core_window A L₀ α ha ha1)
  let N := max Nc (max Ng Nr)
  have hN : 2 ≤ N := hNc.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R γ
  have hnc : Nc ≤ n := (le_max_left Nc (max Ng Nr)).trans hn
  have hng : Ng ≤ n := (le_max_of_le_right (le_max_left Ng Nr) : Ng ≤ N).trans hn
  have hnr : Nr ≤ n := (le_max_of_le_right (le_max_right Ng Nr) : Nr ≤ N).trans hn
  have hβplus : ι β ∈ Jplus := mem_image_of_mem ι hβ
  have hchar := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).2 rfl
  constructor
  · have hb : m ≤ 2 * (n : ℝ) / R ^ 2 :=
      (RadialFiniteWeber.moving_data_b_bounds hβlo hβlo1 (hβloJ β hβ) β.property.2
        (hcoarse (ι β) hβplus n hnc U hU hmin).2).1
    have hpar := RadialMagnetic.lower_parabola_of_minimum
      (hN.trans hn) β.property.1 hU hmin hchar.1 hchar.2
    intro u hu
    have huR : u ≤ R := by linarith only [hu.2, hL₀]
    apply nine_core_coercive_at β.property.1 β.property.2 hfloor
    calc
      _ ≤ m * (R - u) := mul_le_mul_of_nonneg_left (by linarith only [hu.2]) hm.le
      _ ≤ 2 * (n : ℝ) / R ^ 2 * (R - u) :=
        mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr huR)
      _ ≤ (n : ℝ) / u * (1 - u ^ 2 / R ^ 2) :=
        nine_core_angular_lower (Nat.cast_nonneg _) hchar.1 hu.1 huR
      _ ≤ γ u := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hpar u hu.1))
        (div_nonneg (Nat.cast_nonneg _) hu.1.le)
  · intro M hM hMA
    obtain ⟨_, _, hW, hhalf⟩ := hwindow β hβ n hnr U hU hmin
    have hMT : M ≤ R ^ α := hMA.trans hW
    have hMR : M < R := (hMT.trans hhalf).trans_lt (half_lt_self hchar.1)
    refine ⟨hMR, ?_⟩
    intro u hu
    have hu0 : 0 < u := (sub_pos.mpr hMR).trans_le hu.1
    have hM0 : 0 ≤ M := by linarith only [hL₀, hM]
    have hη : M / 2 ≤ R - u := by linarith only [hu.2]
    have hη0 : 0 ≤ R - u := (div_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 2)).trans hη
    have hmem : R - u ∈ Icc Lg (R ^ α) :=
      ⟨by linarith only [hLg, hM, hη], by linarith only [hu.1, hMT]⟩
    have hΦ := (hclear (ι β) hβplus n hng U hU hmin (R - u) hmem).1
    apply nine_core_gaussian_square hu0 (sub_nonneg.mp hη0) hM0 hη hd (hU.2.2.2.1 u hu0).1
    have hφ : U.1 (R - (R - u)) ≤ D * Real.exp (-d * (R - u) ^ 2) :=
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (add_nonneg zero_le_one hη0))).trans hΦ
    rwa [sub_sub_cancel] at hφ

end NineCoercivity

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GiantVortex.Internal

-- 2 ζ² φ (u φ') before integrating on the core and the transition.
private theorem nine_cutoff_absorb {z dz f df u g A : ℝ} (hu : 0 ≤ u)
    (hA : (1 + g ^ 2) / 2 ≤ A) :
    z ^ 2 * (u * (df ^ 2 + g ^ 2 * f ^ 2 + f ^ 2)) - 4 * dz ^ 2 * (u * f ^ 2) ≤
      2 * z * dz * (2 * (f * (u * df))) + z ^ 2 * (2 * (u * (df ^ 2 + A * f ^ 2))) := by
  linarith only [mul_nonneg hu (sq_nonneg (z * df + 2 * dz * f)),
    mul_le_mul_of_nonneg_left hA (mul_nonneg hu (mul_nonneg (sq_nonneg z) (sq_nonneg f)))]

private theorem nine_cutoff_scale {C M : ℝ}
    (hC : ∀ R x : ℝ, |deriv (RadialTrial.scalar R) x| ≤ C) (hM : 0 < M) (R : ℝ) :
    ∃ ζ δ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ u, HasDerivAt ζ (δ u) u) ∧
      (∀ u, u ≤ R - M → ζ u = 1) ∧ (∀ u, u < R - M → δ u = 0) ∧
      (∀ u, R - M / 2 ≤ u → ζ u = 0) ∧
      ∀ u, |δ u| ≤ C * (2 / M) :=
  let t := fun u => (R - M / 2 - u) * (2 / M)
  let ht := fun u => ((hasDerivAt_id' u).const_sub (R - M / 2)).mul_const (2 / M)
  let hs := (RadialTrial.scalar_contDiff 0).differentiable (by simp)
  ⟨fun u => RadialTrial.scalar 0 (t u),
    fun u => deriv (RadialTrial.scalar 0) (t u) * (-1 * (2 / M)),
    (RadialTrial.scalar_contDiff 0).comp ((contDiff_const.sub contDiff_id).mul contDiff_const),
    fun u => (hs (t u)).hasDerivAt.comp u (ht u),
    fun u hu => RadialTrial.scalar_eq_one (by
      dsimp only [t]
      rw [← mul_div_assoc, le_div_iff₀ hM]
      linarith only [hu]),
    fun u hu =>
      have h : 0 + 1 < t u := by
        dsimp only [t]
        rw [← mul_div_assoc, lt_div_iff₀ hM]
        linarith only [hu]
      mul_eq_zero_of_left (RadialTrial.scalar_deriv_zero_right h) _,
    fun u hu => RadialTrial.scalar_eq_zero
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)),
    fun u => by
      rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (show 0 < 2 / M by positivity)]
      exact mul_le_mul_of_nonneg_right (hC 0 (t u)) (by positivity)⟩

private theorem nine_cutoff_integrable {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U) (r : ℝ) :
    IntegrableOn (fun u => u * ((deriv U.1 u) ^ 2 +
      ((n : ℝ) / u * U.2 u) ^ 2 * (U.1 u) ^ 2 + (U.1 u) ^ 2)) (Icc 0 r) :=
  have hsub : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ hu => hu.1
  have hd := hU.2.2.2.2.2.2.2.2.2.1.mono_set hsub
  have hc := hU.2.2.2.2.2.2.2.2.2.2.1.mono_set hsub
  have hs := RadialCore.scalar_weighted_square_integrable (r := r) hU
  (integrableOn_Icc_iff_integrableOn_Ioc (f := _)).mpr (((hd.add hc).add hs).congr_fun
    (fun u hu => by
      have hu0 : 0 < u := hu.1
      dsimp only [Pi.add_apply]
      field_simp) measurableSet_Ioc)

private theorem nine_cutoff_flux {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {ζ δ : ℝ → ℝ} (hd : ∀ u, HasDerivAt ζ (δ u) u) (u : ℝ) (hu : 0 < u) :
    let A := ((n : ℝ) / u * U.2 u) ^ 2 - β * (1 - (U.1 u) ^ 2)
    HasDerivAt (fun v => ζ v ^ 2 * (2 * (U.1 v * (v * deriv U.1 v))))
      (2 * ζ u * δ u * (2 * (U.1 u * (u * deriv U.1 u))) +
        ζ u ^ 2 * (2 * (u * ((deriv U.1 u) ^ 2 + A * (U.1 u) ^ 2)))) u :=
  have reg := RadialVariation.scalar_regularity_of_minimum hU hmin
  have hφ := (reg.1.differentiableOn (by norm_num) |>.differentiableAt
    (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hζ : HasDerivAt (fun v => ζ v ^ 2) (2 * ζ u * δ u) u := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hd u).fun_pow 2
  have hF : HasDerivAt (fun v => U.1 v * (v * deriv U.1 v))
      (u * ((deriv U.1 u) ^ 2 +
        (((n : ℝ) / u * U.2 u) ^ 2 - β * (1 - (U.1 u) ^ 2)) * (U.1 u) ^ 2)) u := by
    convert hφ.mul (reg.2 u hu) using 1
    field_simp
    ring
  hζ.mul (hF.const_mul 2)

-- Integrating the same tested derivative on both pieces cancels the shared
-- endpoint. The remaining error has length M/2 and size O(B/M²).
private theorem nine_cutoff_compare {E F : ℝ → ℝ} {M R B C : ℝ} (hM : 1 ≤ M)
    (hR : M < R) (hB : 0 ≤ B) (hE : IntegrableOn E (Icc 0 (R - M)))
    (hF : ContinuousOn F (Ici 0)) (h0 : F 0 = 0) (hend : F (R - M / 2) = 0)
    (hd : ∀ u, 0 < u → DifferentiableAt ℝ F u)
    (hl : ∀ u ∈ Ioo 0 (R - M), E u ≤ deriv F u)
    (hr : ∀ u ∈ Ioo (R - M) (R - M / 2), -(4 * (C * (2 / M)) ^ 2 * B) ≤ deriv F u) :
    (∫ u in Ioc 0 (R - M), E u) ≤ 8 * C ^ 2 * B := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have ha := sub_pos.mpr hR
  have hab : R - M ≤ R - M / 2 := by linarith only [hm]
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ha.le
    (hF.mono (fun _ hu => hu.1))
    (fun u hu => (hd u hu.1).hasDerivAt.hasDerivWithinAt) hE hl
  have hc : IntegrableOn (fun _ => -(4 * (C * (2 / M)) ^ 2 * B)) (Icc (R - M) (R - M / 2)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hj := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (hF.mono (fun _ hu => ha.le.trans hu.1))
    (fun u hu => (hd u (ha.trans hu.1)).hasDerivAt.hasDerivWithinAt) hc hr
  rw [intervalIntegral.integral_of_le ha.le, h0, sub_zero] at hi
  rw [intervalIntegral.integral_const, smul_eq_mul, hend, zero_sub] at hj
  calc
    _ ≤ F (R - M) := hi
    _ ≤ (8 * C ^ 2 * B) / M := by
      have he : (R - M / 2 - (R - M)) * -(4 * (C * (2 / M)) ^ 2 * B) =
          -(8 * C ^ 2 * B / M) := by
        field_simp
        ring
      rw [he] at hj
      exact neg_le_neg_iff.mp hj
    _ ≤ 8 * C ^ 2 * B := div_le_self (by positivity) hM

private theorem nine_cutoff :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
      (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
      ∀ R M B : ℝ, 1 ≤ M → M < R → 0 ≤ B →
        let γ := fun u => (n : ℝ) / u * U.2 u
        (∀ u ∈ Ioc 0 (R - M / 2),
          (1 + (γ u) ^ 2) / 2 ≤ (γ u) ^ 2 - β * (1 - (U.1 u) ^ 2)) →
        (∀ u ∈ Icc (R - M) (R - M / 2), u * (U.1 u) ^ 2 ≤ B) →
        (∫ u in Ioc 0 (R - M),
          u * ((deriv U.1 u) ^ 2 + (γ u) ^ 2 * (U.1 u) ^ 2 + (U.1 u) ^ 2)) ≤ D * B := by
  obtain ⟨C, hC, hc⟩ := RadialTrial.exists_scalar_deriv_bound
  refine ⟨8 * C ^ 2, by positivity, ?_⟩
  intro n hn β hβ U hU hmin R M B hM hR hB γ hco hbound
  have hm := zero_lt_one.trans_le hM
  obtain ⟨ζ, δ, _, hd, hl, hδl, hr, hδ⟩ := nine_cutoff_scale hc hm R
  let F := fun u => ζ u ^ 2 * (2 * (U.1 u * (u * deriv U.1 u)))
  let E := fun u => u * ((deriv U.1 u) ^ 2 + (γ u) ^ 2 * (U.1 u) ^ 2 + (U.1 u) ^ 2)
  have hflux := nine_cutoff_flux hU hmin hd
  have hdiff : ∀ u, 0 < u → DifferentiableAt ℝ F u :=
    fun u hu => (hflux u hu).differentiableAt
  have h0 : F 0 = 0 := by simp only [F, zero_mul, mul_zero]
  have hend : F (R - M / 2) = 0 := by
    simp only [F, hr _ le_rfl, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto ζ (𝓝[>] 0) (𝓝 (ζ 0)) :=
      (hd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hs := hU.2.2.2.2.1.mul
      (RadialOrigin.scalar_flux_tendsto_zero_of_minimum hn hβ hU hmin)
    simpa only [mul_zero] using (hz.pow 2).mul (hs.const_mul 2)
  have hcont := RadialOriginNormalization.continuousOn_closed_ray_of_trace
    (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt) hlim h0
  have htest : ∀ u ∈ Ioc 0 (R - M / 2),
      ζ u ^ 2 * E u - 4 * (δ u) ^ 2 * (u * (U.1 u) ^ 2) ≤ deriv F u := by
    intro u hu
    rw [(hflux u hu.1).deriv]
    exact nine_cutoff_absorb hu.1.le (hco u hu)
  refine nine_cutoff_compare (C := C) hM hR hB (nine_cutoff_integrable hU _) hcont h0 hend
    hdiff ?_ ?_
  · intro u hu
    have hub : u ≤ R - M / 2 := by linarith only [hu.2, hm]
    simpa only [hl u hu.2.le, hδl u hu.2, one_pow, one_mul, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, sub_zero] using htest u ⟨hu.1, hub⟩
  · intro u hu
    have hu0 := (sub_pos.mpr hR).trans hu.1
    have hpos : 0 ≤ ζ u ^ 2 * E u := by dsimp only [E]; positivity
    have hsq := (sq_le_sq₀ (abs_nonneg (δ u)) (show 0 ≤ C * (2 / M) by positivity)).mpr (hδ u)
    rw [sq_abs] at hsq
    have hcost := mul_le_mul (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 by norm_num))
      (hbound u ⟨hu.1.le, hu.2.le⟩) (by positivity) (by positivity)
    exact le_trans (by linarith only [hpos, hcost]) (htest u ⟨hu0, hu.2.le⟩)

end GiantVortex.Internal
end

public section
open Set MeasureTheory Filter
namespace GiantVortex.Internal

-- Integrate only the strip outside the core already estimated at T.
private theorem nine_strip_integral {R T M W : ℝ} {F : ℝ → ℝ}
    (hM : 1 ≤ M) (hMT : M ≤ T) (hTR : T < R) (hW : 0 ≤ W)
    (hi : IntegrableOn F (Icc 0 (R - M)))
    (hle : ∀ u ∈ Ioc (R - T) (R - M), F u ≤ W * R) :
    (∫ u in Ioc 0 (R - M), F u) ≤ (∫ u in Ioc 0 (R - T), F u) + W * T * R := by
  have ha := (sub_pos.mpr hTR).le
  have hab := sub_le_sub_left hMT R
  have hi₀ : IntegrableOn F (Ioc 0 (R - T)) :=
    hi.mono_set (fun _ hu => ⟨hu.1.le, hu.2.trans hab⟩)
  have hi₁ : IntegrableOn F (Ioc (R - T) (R - M)) :=
    hi.mono_set (fun _ hu => ⟨ha.trans hu.1.le, hu.2⟩)
  rw [← Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union
    (disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv.1)) measurableSet_Ioc hi₀ hi₁]
  apply add_le_add le_rfl
  have hc : IntegrableOn (fun _ : ℝ => W * R) (Ioc (R - T) (R - M)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine (setIntegral_mono_on hi₁ hc measurableSet_Ioc hle).trans ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hR : 0 < R := by linarith
  have hm : 0 < M := by linarith
  linarith only [mul_nonneg hm.le (mul_nonneg hW hR.le)]

private theorem nine_strip (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ W : ℝ, 0 < W ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let γ := fun u => (n : ℝ) / u * U.2 u
            let F := fun u => u * ((deriv U.1 u)^2 + (γ u)^2 * (U.1 u)^2 + (U.1 u)^2)
            ∀ M : ℝ, 1 ≤ M → M ≤ T → T < R → IntegrableOn F (Icc 0 (R - M)) →
              (∫ u in Ioc 0 (R - M), F u) ≤ (∫ u in Ioc 0 (R - T), F u) + W * R := by
  obtain ⟨b, _, hb, _, _, hlow⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  have hTp := zero_lt_one.trans_le hT
  obtain ⟨D, hD, N, hN, jets⟩ := RadialCore.exists_uniform_translated_c2_bounds b hb T hTp.le
  let Z := D^2 + D^2 * D^2 + D^2
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨Z * T, mul_pos hZ hTp, N, by omega, ?_⟩
  intro β hβ n hn U hU hmin R γ F M hM hMT hTR hi
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    β.property.1 hU hmin R).mpr rfl
  have hj := jets n hn β (hlow β (subset_closure hβ)) β.property.2.le U hU hmin R hchar.1 hchar.2
  apply nine_strip_integral hM hMT hTR hZ.le hi
  intro u hu
  have hu0 := (sub_pos.mpr hTR).trans hu.1
  have huR : u ≤ R := by linarith only [hu.2, hM]
  obtain ⟨hf, hg, hp, _⟩ := hj.2.2.2.2 (u - R)
    (show u - R ∈ Icc (-T) T from ⟨by linarith only [hu.1], by linarith⟩)
  rw [deriv_comp_const_add] at hp
  simp only [show R + (u - R) = u by ring] at hf hg hp
  dsimp only [F, γ, Z]
  rw [mul_comm _ R]
  exact mul_le_mul huR (add_le_add (add_le_add (sq_le_sq.mpr (hp.trans (le_abs_self _)))
    (mul_le_mul (sq_le_sq.mpr (hg.trans (le_abs_self _))) (sq_le_sq.mpr (hf.trans (le_abs_self _)))
      (sq_nonneg _) (sq_nonneg _))) (sq_le_sq.mpr (hf.trans (le_abs_self _))))
    (by positivity) (hTp.trans hTR).le

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem core_caccioppoli_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c L₀ : ℝ, 0 < c ∧ 1 ≤ L₀ ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let γ := fun u => (n : ℝ) / u * U.2 u
            (∀ u ∈ Ioc 0 (R - L₀),
              (1 + (γ u)^2) / 2 ≤ (γ u)^2 - (β : ℝ) * (1 - (U.1 u)^2)) ∧
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              (∫ u in Ioc 0 (R - M), u * ((deriv U.1 u)^2 + (γ u)^2 * (U.1 u)^2 + (U.1 u)^2))
                ≤ C + C * R * Real.exp (-c * M^2) :=
by
  intro J hJ hJo α ha ha1
  obtain ⟨c, L, B, hc, hL, hB, hcore⟩ := nine_core_data J hJ hJo α ha ha1
  let T := 2 * L
  have hT : 1 ≤ T := by dsimp only [T]; linarith
  obtain ⟨D, hD, hcut⟩ := nine_cutoff
  obtain ⟨W, hW, Nw, _, hstrip⟩ := nine_strip J hJ T hT
  refine ⟨c, L, hc, hL, ?_⟩
  intro A
  obtain ⟨Nc, hNc, hdata⟩ := hcore A
  let C := D * B + W * Real.exp (c * T^2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, max Nc Nw, hNc.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R γ
  have hcn : Nc ≤ n := (le_max_left _ _).trans hn
  have hwn : Nw ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hco, hzone⟩ := hdata β hβ n hcn U hU hmin
  refine ⟨hco, ?_⟩
  let F := fun u => u * ((deriv U.1 u)^2 + (γ u)^2 * (U.1 u)^2 + (U.1 u)^2)
  let I := fun m => ∫ u in Ioc 0 (R - m), F u
  have hR : 0 < R := ((radialMagneticRadius_characterization (hNc.trans hcn)
    β.property.1 hU hmin R).mpr rfl).1
  have hlarge (m : ℝ) (hm : T ≤ m) (hm' : m ≤ max T (A * Real.sqrt (Real.log R))) :
      m < R ∧ I m ≤ D * (B * R * Real.exp (-c * m^2)) := by
    obtain ⟨hmR, hu⟩ := hzone m hm hm'
    refine ⟨hmR, hcut n (hNc.trans hcn) β β.property.1 U hU hmin R m _
      (hT.trans hm) hmR (by positivity) ?_ hu⟩
    intro u hx
    apply hco u
    exact ⟨hx.1, hx.2.trans (sub_le_sub_left (by unfold T at hm; linarith only [hm]) R)⟩
  intro M hM hMA
  have hm := zero_lt_one.trans_le hM
  change M < R ∧ I M ≤ C + C * R * Real.exp (-c * M^2)
  rcases le_total T M with hle | hle
  · obtain ⟨hmR, hi⟩ := hlarge M hle (hMA.trans (le_max_right _ _))
    refine ⟨hmR, hi.trans ?_⟩
    have hextra : 0 ≤ W * Real.exp (c * T^2) * R * Real.exp (-c * M^2) := by positivity
    unfold C at hC ⊢
    linarith only [hC, hextra]
  · obtain ⟨htR, hi⟩ := hlarge T le_rfl (le_max_left _ _)
    have hdiff : I M ≤ I T + W * R := hstrip β hβ n hwn U hU hmin M hM hle htR
      (nine_cutoff_integrable hU (R - M))
    have he : Real.exp (-c * T^2) ≤ Real.exp (-c * M^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ hm.le hle 2) (neg_nonpos.mpr hc.le))
    have h₁ := mul_le_mul_of_nonneg_left he
      (show 0 ≤ D * B * R by positivity)
    have h₂ := mul_le_mul_of_nonneg_left he
      (show 0 ≤ W * Real.exp (c * T^2) * R by positivity)
    rw [show W * Real.exp (c * T^2) * R * Real.exp (-c * T^2) = W * R from by
      rw [mul_right_comm _ R, mul_assoc W, ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, mul_one]] at h₂
    refine ⟨hle.trans_lt htR, ?_⟩
    unfold C at hC ⊢
    linarith only [hC, h₁, h₂, hi, hdiff]

end GiantVortex.Internal
end
