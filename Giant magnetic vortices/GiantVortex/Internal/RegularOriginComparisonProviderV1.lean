module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected
import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
import GiantVortex.EmptyCoreUniformParameters
import GiantVortex.EmptyCoreNormalizedBounds
import GiantVortex.EmptyCoreHalfWindowPotential
import GiantVortex.EmptyCoreWeberCoefficientComparison
import GiantVortex.UniformNormalizedWeberModel
import GiantVortex.LogarithmicWindowCubic
import GiantVortex.LogarithmicWindowExponent
import GiantVortex.ScalarSlopeUpperBound
import GiantVortex.ScalarRiccatiComparison
import GiantVortex.RiccatiInnerAbsorption
import GiantVortex.NormalizedScalarWindowComparison
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal
open EmptyCore RadialFrobenius

/-- Complete regular-origin and Weber comparison for actual radial minimizers,
with the manuscript's backward Riccati argument and common normalized witnesses. -/
theorem regular_origin_comparison_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
                ∃ d e : C(Ici K, ℝ),
                  d ⟨K, le_rfl⟩ = 1 ∧
                  (∀ x : Ici K, 0 < d x) ∧
                  Tendsto d (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                  (∃ f g : ℝ → ℝ,
                    (∀ x : Ici K, f x = d x ∧ g x = e x) ∧
                    (∀ x : Ici K,
                      HasDerivWithinAt f (e x) (Ici K) (x : ℝ) ∧
                      HasDerivWithinAt g (((β : ℝ) * (x : ℝ) ^ 2 - β) * d x)
                        (Ici K) (x : ℝ))) ∧
                  ∀ n : ℕ, ∀ hn : N ≤ n,
                    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                      let Λ := Clog * Real.sqrt (Real.log R)
                      let V₀ : ℝ → ℝ := fun η =>
                        ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                          1 / (4 * (R - η) ^ 2)
                      K < Λ ∧ 2 * Λ < R - 1 ∧
                      ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                        D ⟨K, le_rfl, hKR⟩ = 1 ∧
                        (∃ F G : ℝ → ℝ,
                          (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                          (∀ x : Ico K R,
                            HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                            HasDerivWithinAt G (V₀ x * D x) (Ico K R) (x : ℝ))) ∧
                        (∃ a : ℝ, 0 < a ∧
                          Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                        (∀ x : Ico K R,
                          0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                            |-E x / D x - Real.sqrt (V₀ x)| ≤
                              C * Real.sqrt (V₀ x) / (1 + (x : ℝ))) ∧
                        (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                          D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ η ∈ Icc K (2 * Λ),
                          c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                          |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C ∧
                          |V₀ η - ((β : ℝ) * η ^ 2 - β)| +
                            (1 + η)⁻¹ * |deriv (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) η| ≤
                              C * (1 + η) ^ 3 / R) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ 2 * Λ →
                          |-E x / D x - -e ⟨x, x.property.1⟩ / d ⟨x, x.property.1⟩| ≤
                            C * (1 + (x : ℝ)) ^ 2 / R +
                              C * (1 + 2 * Λ) ^ C * Real.exp (-c * ((2 * Λ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ Λ →
                          |D x - d ⟨x, x.property.1⟩| +
                            (1 + (x : ℝ))⁻¹ * |E x - e ⟨x, x.property.1⟩| ≤
                              C / R * (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))) :=
by
  intro J hJ hconn
  obtain ⟨m, hm, Kcore, hKcore, hcore⟩ := exists_uniform_core_parameters J hJ
  obtain ⟨βlo, _, hβlo, _, _, hβbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  let mmodel := Real.sqrt βlo
  have hmmodel : 0 < mmodel := Real.sqrt_pos.mpr hβlo
  obtain ⟨Kmodel, _hKmodel, Bmodel, hBmodel, hmodel⟩ := exists_uniform_normalized_weber_model hmmodel
  obtain ⟨Aloc, hAloc, Nloc, _hNloc, hloc⟩ := preliminary_radius_localization J hJ hconn
  let c := min (m / 8) (min (mmodel / 8) (m ^ 2 / 8))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcm : c ≤ m / 8 := min_le_left _ _
  have hcmodel : c ≤ mmodel / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hcV : c ≤ m ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let H : ℝ := 16 / m
  have hH : 0 < H := by positivity
  let Breg : ℝ := 32 * (1 + H)
  have hBreg : 0 < Breg := by positivity
  let Aerr : ℝ := 32 * Aloc + 178
  have hAerr : 0 < Aerr := by positivity
  let Hker : ℝ := 4 / c + 4 / c ^ 2
  have hHker : 0 < Hker := by positivity
  let Bterm := Breg + Bmodel
  have hBterm : 0 < Bterm := add_pos hBreg hBmodel
  let Qerr := Aerr * Hker + 3 * Bterm
  have hQerr : 0 < Qerr := by positivity
  let Cjet := (2 * (1 + Breg) + 1) * Qerr
  have hCjet : 0 < Cjet := by positivity
  have hAH : 0 < Aerr * Hker := mul_pos hAerr hHker
  let C := 1024 + H + Aerr + Aerr * Hker + Bterm + Cjet + 1
  have hC : 0 < C := by positivity
  have hC1024 : 1024 ≤ C := by dsimp only [C]; linarith only [hH, hAerr, hAH, hBterm, hCjet]
  have hCH : H ≤ C := by dsimp only [C]; linarith only [hAerr, hAH, hBterm, hCjet]
  have hCA : Aerr ≤ C := by dsimp only [C]; linarith only [hH, hAH, hBterm, hCjet]
  have hCAH : Aerr * Hker ≤ C := by dsimp only [C]; linarith only [hH, hAerr, hBterm, hCjet]
  have hCB : Bterm ≤ C := by dsimp only [C]; linarith only [hH, hAerr, hAH, hCjet]
  have hCJ : Cjet ≤ C := by dsimp only [C]; linarith only [hH, hAerr, hAH, hBterm]
  have hC1 : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 1024).trans hC1024
  refine ⟨1 + 1 / c, by positivity, ?_⟩
  intro Clog hClog
  refine ⟨max 4 (max Kcore Kmodel), lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _), ?_⟩
  intro K hK
  have hK4 : 4 ≤ K := (le_max_left _ _).trans hK
  have hKc : Kcore ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKm : Kmodel ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK1 : 1 ≤ K := by linarith only [hK4]
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hClog0 : 0 < Clog := lt_of_lt_of_le (by positivity : 0 < 1 + 1 / c) hClog
  obtain ⟨Nc, hNc, hcdata⟩ := hcore K hKc
  obtain ⟨Ns, _hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  have hsmallE : ∀ᶠ R : ℝ in atTop,
      Qerr / R * (1 + Clog * Real.sqrt (Real.log R)) ^ 3 ≤ 1 := by
    have ht := (logarithmic_window_cubic_tendsto_zero Clog).const_mul Qerr
    filter_upwards [ht.eventually_lt_const (by simpa only [mul_zero] using (zero_lt_one : (0 : ℝ) < 1))] with R hR
    convert hR.le using 1; ring
  obtain ⟨Nr, _hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    ((logarithmic_window_eventually Clog K hClog0).and hsmallE)
  let N := max (max Nc Nloc) (max Ns Nr)
  have hNcN : Nc ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hNlN : Nloc ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hNsN : Ns ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNrN : Nr ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hN : 2 ≤ N := hNc.trans hNcN
  refine ⟨c, hc, C, hC, 3, N, hN, ?_⟩
  intro β hβ
  have hνlo : mmodel ≤ Real.sqrt (β : ℝ) := Real.sqrt_le_sqrt (hβbound β (subset_closure hβ))
  have hν2 : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [β.property.2]⟩
  obtain ⟨d, e, hdc, hec, hdK, hdlim, hde, hdRatio⟩ :=
    hmodel (Real.sqrt (β : ℝ)) hνlo hν2 K hKm
  let dC : C(Ici K, ℝ) := ⟨fun x => d x, hdc.comp continuous_subtype_val⟩
  let eC : C(Ici K, ℝ) := ⟨fun x => e x, hec.comp continuous_subtype_val⟩
  have hmodelWithin : ∀ x : Ici K,
      HasDerivWithinAt d (e x) (Ici K) (x : ℝ) ∧
      HasDerivWithinAt e (((β : ℝ) * (x : ℝ) ^ 2 - β) * d x) (Ici K) (x : ℝ) := by
    intro x
    refine ⟨(hde x x.property).2.1.hasDerivWithinAt, ?_⟩
    simpa only [Real.sq_sqrt β.property.1.le] using
      (hde x x.property).2.2.1.hasDerivWithinAt (s := Ici K)
  refine ⟨dC, eC, hdK, (fun x => (hde x x.property).1), hdlim.comp tendsto_comap,
    ⟨d, e, (fun _ => ⟨rfl, rfl⟩), hmodelWithin⟩, ?_⟩
  intro n hn U hU hmin R Λ V₀
  have hnc : Nc ≤ n := hNcN.trans hn
  have hnl : Nloc ≤ n := hNlN.trans hn
  have hns : Ns ≤ n := hNsN.trans hn
  have hnr : Nr ≤ n := hNrN.trans hn
  have hdata : K < R ∧ 1 ≤ K ∧ 4 ≤ m * K ∧ m ≤ (n : ℝ) / R ^ 2 :=
    hcdata β hβ n hnc U hU hmin
  have hwindow : (2 < R ∧ K < Λ ∧ 2 * Λ < R / 2) ∧
      Qerr / R * (1 + Λ) ^ 3 ≤ 1 := hr β hβ n hnr U hU hmin
  have hRp : 0 < R := (by norm_num : (0 : ℝ) < 2).trans hwindow.1.1
  have hR1 : 1 ≤ R := by linarith only [hwindow.1.1]
  have hΛp : 0 < Λ := (zero_lt_one.trans_le hK1).trans hwindow.1.2.1
  have hTR : 2 * Λ < R := by linarith only [hwindow.1.2.2, hRp]
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN.trans hn)
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hslope := hs ⟨β, hβ⟩ n hns U hU hmin
  change |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < 1 at hslope
  have hq : (n : ℝ) / R ^ 2 ≤ 2 := by
    have hh := (abs_lt.mp hslope).2
    rw [mul_div_assoc] at hh
    linarith only [hh, hν2]
  have hsharp := (hloc β hβ n hnl U hU hmin).2
  change |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| ≤ Aloc / R at hsharp
  let af := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
  let bf := (n : ℝ) ^ 2 / (4 * R ^ 4)
  have hB : 0 < branch n af bf (R - K) :=
    (branch_empty_core_positive n β.property.2.le hm hK1 hdata.2.2.1 hdata.1 hdata.2.2.2
      (R - K) ⟨sub_pos.mpr hdata.1, le_rfl⟩).1
  let D := normalizedValueMap n af bf K R
  let E := normalizedJetMap n af bf K R
  let F : ℝ → ℝ := fun t => branch n af bf (R - t) / branch n af bf (R - K)
  let G : ℝ → ℝ := fun t => -deriv (branch n af bf) (R - t) / branch n af bf (R - K)
  have hDK : D ⟨K, le_rfl, hdata.1⟩ = 1 :=
    normalized_value_at_left n af bf hdata.1 hB.ne'
  have hFG : ∀ x : Ico K R,
      HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
      HasDerivWithinAt G (V₀ x * D x) (Ico K R) (x : ℝ) := by
    intro x
    have hj := normalized_maps_jets n af bf K R x
    refine ⟨hj.1, hj.2.congr_deriv ?_⟩
    exact congrArg (fun v => v * D x)
      (potential_specialization n R β (R - x) hRp.ne' (sub_pos.mpr x.property.2).ne')
  have hreg : ∀ x : Ico K R,
      0 < D x ∧ m / 4 * (1 + (x : ℝ)) ≤ -E x / D x ∧
      |-E x / D x - Real.sqrt (V₀ x)| ≤ H * Real.sqrt (V₀ x) / (1 + (x : ℝ)) := by
    intro x
    obtain ⟨hpositive, hlower, herror0, herror⟩ :=
      normalized_log_bounds n hn1 β.property.2.le hm hK4 hdata.2.2.1 hdata.1 hdata.2.2.2 x
    have hx4 : 4 ≤ (x : ℝ) := hK4.trans x.property.1
    have hw : 0 < 1 + (x : ℝ) := by linarith only [hx4]
    have hπ := Real.sqrt_nonneg (V₀ x)
    refine ⟨hpositive, hlower, ?_⟩
    rw [abs_of_nonneg herror0]
    apply herror.trans
    calc
      _ = H * Real.sqrt (V₀ x) / (1 + (x : ℝ)) ^ 2 := by ring
      _ ≤ H * Real.sqrt (V₀ x) / (1 + (x : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hH.le hπ) hw (by nlinarith only [hx4])
  have hdom : Icc K (2 * Λ) ⊆ Ico K R :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hTR⟩
  have hcoeff : ∀ η ∈ Icc K (2 * Λ),
      m ^ 2 / 8 * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ 1024 * (1 + η) ^ 2 ∧
      |deriv V₀ η| ≤ 1024 * (1 + η) ∧ |deriv (deriv V₀) η| ≤ 1024 ∧
      |V₀ η - ((β : ℝ) * η ^ 2 - β)| +
        (1 + η)⁻¹ * |deriv (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) η| ≤
        Aerr * (1 + η) ^ 3 / R := by
    intro η hη
    have hη0 : 0 ≤ η := hK0.trans hη.1
    have hηR : η ≤ R / 2 := hη.2.trans hwindow.1.2.2.le
    have hu : R - η ∈ Ioc (0 : ℝ) (R - K) :=
      ⟨sub_pos.mpr (hdom hη).2, sub_le_sub_left hη.1 R⟩
    have hlo := potential_quadratic_lower n β.property.2.le hm hK1 hdata.2.2.1 hdata.2.2.2 hu
    simp only [sub_sub_cancel] at hlo
    refine ⟨hlo,
      half_window_potential_upper (Nat.cast_nonneg n) hwindow.1.1.le β.property.1.le hη0 hηR hq,
      half_window_potential_deriv_upper (Nat.cast_nonneg n) hwindow.1.1.le hη0 hηR hq,
      half_window_potential_second_deriv_upper hnreal hwindow.1.1.le hηR hq, ?_⟩
    simpa only [Real.sq_sqrt β.property.1.le] using
      potential_weber_coefficient_comparison (Nat.cast_nonneg n) hwindow.1.1.le
        (Real.sqrt_nonneg (β : ℝ)) hν2 hAloc.le hη0 hηR hq hsharp
  have hFC : ContinuousOn F (Icc K (2 * Λ)) :=
    fun t ht => ((hFG ⟨t, hdom ht⟩).1.continuousWithinAt).mono hdom
  have hGC : ContinuousOn G (Icc K (2 * Λ)) :=
    fun t ht => ((hFG ⟨t, hdom ht⟩).2.continuousWithinAt).mono hdom
  have hFpos : ∀ t ∈ Icc K (2 * Λ), 0 < F t :=
    fun t ht => (hreg ⟨t, hdom ht⟩).1
  have hdpos : ∀ t ∈ Icc K (2 * Λ), 0 < d t :=
    fun t ht => (hde t ht.1).1
  have hFd : ∀ t ∈ Ioo K (2 * Λ), HasDerivAt F (G t) t := by
    intro t ht
    exact (hFG ⟨t, ht.1.le, ht.2.trans hTR⟩).1.hasDerivAt
      (Ico_mem_nhds_iff.mpr ⟨ht.1, ht.2.trans hTR⟩)
  have hGd : ∀ t ∈ Ioo K (2 * Λ), HasDerivAt G (V₀ t * F t) t := by
    intro t ht
    exact (hFG ⟨t, ht.1.le, ht.2.trans hTR⟩).2.hasDerivAt
      (Ico_mem_nhds_iff.mpr ⟨ht.1, ht.2.trans hTR⟩)
  have hdd : ∀ t ∈ Ioo K (2 * Λ), HasDerivAt d (e t) t :=
    fun t ht => (hde t ht.1.le).2.1
  have hed : ∀ t ∈ Ioo K (2 * Λ),
      HasDerivAt e (((β : ℝ) * t ^ 2 - β) * d t) t := by
    intro t ht
    simpa only [Real.sq_sqrt β.property.1.le] using (hde t ht.1.le).2.2.1
  have hVC : ContinuousOn V₀ (Icc K (2 * Λ)) := by
    intro t ht
    exact (potential_hasDerivAt (n : ℝ) R (β : ℝ) t
      (sub_pos.mpr (hdom ht).2).ne').continuousAt.continuousWithinAt
  have hVW : ContinuousOn (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) (Icc K (2 * Λ)) :=
    hVC.sub (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn)
  have hlinear : ∀ t ∈ Icc K (2 * Λ), |-G t / F t| ≤ Breg * (1 + t) := by
    intro t ht
    have hw : 1 ≤ 1 + t := by linarith only [hK0, ht.1]
    have hh := scalar_slope_linear_upper hw hH.le (by norm_num : (0 : ℝ) ≤ 1024)
      (hcoeff t ht).2.1 (hreg ⟨t, hdom ht⟩).2.2
    rw [show Real.sqrt (1024 : ℝ) = 32 by
      exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at hh
    change |-G t / F t| ≤ (1 + H) * 32 * (1 + t) at hh
    calc
      _ ≤ (1 + H) * 32 * (1 + t) := hh
      _ = _ := by dsimp only [Breg]; ring
  have hsum : ∀ t ∈ Icc K (2 * Λ), 2 * c * t ≤ -G t / F t + -e t / d t := by
    intro t ht
    have hw : 0 ≤ 1 + t := by linarith only [hK0, ht.1]
    have hm2 : 2 * c ≤ m / 4 := by linarith only [hcm]
    have hg0 : 0 ≤ -e t / d t :=
      (mul_nonneg (div_nonneg hmmodel.le (by norm_num)) hw).trans (hde t ht.1).2.2.2.1
    calc
      2 * c * t ≤ 2 * c * (1 + t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ m / 4 * (1 + t) := mul_le_mul_of_nonneg_right hm2 hw
      _ ≤ -G t / F t := (hreg ⟨t, hdom ht⟩).2.1
      _ ≤ -G t / F t + -e t / d t := le_add_of_nonneg_right hg0
  have hforcing : ∀ t ∈ Icc K (2 * Λ),
      |V₀ t - ((β : ℝ) * t ^ 2 - β)| ≤ Aerr / R * (1 + t) ^ 3 := by
    intro t ht
    have hnonneg : 0 ≤ (1 + t)⁻¹ *
        |deriv (fun s => V₀ s - ((β : ℝ) * s ^ 2 - β)) t| :=
      mul_nonneg (inv_nonneg.mpr (by linarith only [hK0, ht.1])) (abs_nonneg _)
    have hh := (le_add_of_nonneg_right hnonneg).trans (hcoeff t ht).2.2.2.2
    convert hh using 1; ring
  have hT : 2 * Λ ∈ Icc K (2 * Λ) :=
    ⟨by linarith only [hwindow.1.2.1, hΛp], le_rfl⟩
  have hterminal : |-G (2 * Λ) / F (2 * Λ) - -e (2 * Λ) / d (2 * Λ)| ≤
      Bterm * (1 + 2 * Λ) := by
    calc
      _ ≤ |-G (2 * Λ) / F (2 * Λ)| + |-e (2 * Λ) / d (2 * Λ)| := abs_sub _ _
      _ ≤ Breg * (1 + 2 * Λ) + Bmodel * (1 + 2 * Λ) :=
        add_le_add (hlinear _ hT) (hde _ hT.1).2.2.2.2
      _ = _ := by ring
  have hfinite : ∀ η ∈ Icc K (2 * Λ),
      |-G η / F η - -e η / d η| ≤ Aerr / R * Hker * (1 + η) ^ 2 +
        Bterm * (1 + 2 * Λ) * Real.exp (-c * ((2 * Λ) ^ 2 - η ^ 2)) :=
    scalar_riccati_comparison hK1 hc hAerr.le hRp hFC hGC hdc.continuousOn hec.continuousOn
      hVW hFpos hdpos hFd hGd hdd hed hsum hforcing hterminal
  have hInner : Icc K Λ ⊆ Icc K (2 * Λ) :=
    fun _ ht => ⟨ht.1, ht.2.trans (by linarith only [hΛp])⟩
  have hInnerO : Ioo K Λ ⊆ Ioo K (2 * Λ) :=
    fun _ ht => ⟨ht.1, ht.2.trans_le (by linarith only [hΛp])⟩
  have hΛR : Λ ≤ R := by linarith only [hTR, hΛp]
  have hlog : Real.log R ≤ c * Λ ^ 2 := logarithmic_window_exponent_lower hc hClog hR1
  have hinner : ∀ t ∈ Icc K Λ,
      |-G t / F t - -e t / d t| ≤ Qerr / R * (1 + t) ^ 2 := by
    intro t ht
    exact riccati_inner_absorption hR1 hΛp.le hΛR (hK0.trans ht.1) ht.2 hc.le hlog hBterm.le
      (hfinite t (hInner ht))
  have hmodelDecay : ∀ t ∈ Icc K Λ, d t ≤ Real.exp (-c * (t ^ 2 - K ^ 2)) := by
    intro t ht
    have hh := hdRatio K le_rfl t ht.1
    rw [hdK, div_one] at hh
    have hsq : 0 ≤ t ^ 2 - K ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hK0 ht.1 2)
    have he := neg_le_neg (mul_le_mul_of_nonneg_right hcmodel hsq)
    exact hh.trans (Real.exp_le_exp.mpr (by simpa only [neg_mul] using he))
  have hDeltaC : ContinuousOn (fun t => -G t / F t - -e t / d t) (Icc K (2 * Λ)) :=
    (hGC.neg.div hFC (fun t ht => (hFpos t ht).ne')).sub
      (hec.continuousOn.neg.div hdc.continuousOn (fun t ht => (hdpos t ht).ne'))
  have hvalue : ∀ η ∈ Icc K Λ,
      |F η - d η| + (1 + η)⁻¹ * |G η - e η| ≤
        Cjet / R * (1 + η) ^ 3 * Real.exp (-c * (η ^ 2 - K ^ 2)) :=
    normalized_scalar_window_comparison hK1 hQerr.le hBreg.le hRp hDK hdK
      (hFC.mono hInner) hdc.continuousOn
      (fun t ht => hFpos t (hInner ht)) (fun t ht => hdpos t (hInner ht))
      (fun t ht => hFd t (hInnerO ht)) (fun t ht => hdd t (hInnerO ht))
      (hDeltaC.mono hInner) (fun t ht => hlinear t (hInner ht)) hinner hmodelDecay hwindow.2
  have hfull : ∀ x : Ico K R, 0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
      |-E x / D x - Real.sqrt (V₀ x)| ≤ C * Real.sqrt (V₀ x) / (1 + (x : ℝ)) := by
    intro x
    have hw : 0 < 1 + (x : ℝ) := by linarith only [hK0, x.property.1]
    refine ⟨(hreg x).1, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hcm, hm] : c ≤ m / 4) hw.le).trans
        (hreg x).2.1
    · exact (hreg x).2.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCH (Real.sqrt_nonneg _)) hw.le)
  have hGauss : ∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
      D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) := by
    intro x y hxy
    have hh := normalized_gaussian_ratio n hn1 β.property.2.le hm hK4
      hdata.2.2.1 hdata.1 hdata.2.2.2 x y hxy
    have hgap : 0 ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (hK0.trans x.property.1) hxy 2)
    have he := neg_le_neg (mul_le_mul_of_nonneg_right hcm hgap)
    calc
      D y / D x ≤ Real.exp (-(m / 8) * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) := hh
      _ ≤ Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (by simpa only [neg_mul] using he)
      _ ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) :=
        by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  have hcoeffFinal : ∀ η ∈ Icc K (2 * Λ),
      c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
      |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C ∧
      |V₀ η - ((β : ℝ) * η ^ 2 - β)| +
        (1 + η)⁻¹ * |deriv (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) η| ≤
          C * (1 + η) ^ 3 / R := by
    intro η hη
    have hw : 0 ≤ 1 + η := by linarith only [hK0, hη.1]
    have hh := hcoeff η hη
    exact ⟨(mul_le_mul_of_nonneg_right hcV (sq_nonneg _)).trans hh.1,
      hh.2.1.trans (mul_le_mul_of_nonneg_right hC1024 (sq_nonneg _)),
      hh.2.2.1.trans (mul_le_mul_of_nonneg_right hC1024 hw),
      hh.2.2.2.1.trans hC1024,
      hh.2.2.2.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCA (pow_nonneg hw 3)) hRp.le)⟩
  have hSlopeFinal : ∀ x : Ico K R, (x : ℝ) ≤ 2 * Λ →
      |-E x / D x - -e x / d x| ≤ C * (1 + (x : ℝ)) ^ 2 / R +
        C * (1 + 2 * Λ) ^ C * Real.exp (-c * ((2 * Λ) ^ 2 - (x : ℝ) ^ 2)) := by
    intro x hx
    have ht : (x : ℝ) ∈ Icc K (2 * Λ) := ⟨x.property.1, hx⟩
    have hmain : Aerr / R * Hker * (1 + (x : ℝ)) ^ 2 ≤ C * (1 + (x : ℝ)) ^ 2 / R := by
      calc
        _ = (Aerr * Hker) * (1 + (x : ℝ)) ^ 2 / R := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCAH (sq_nonneg _)) hRp.le
    have hwT : 1 ≤ 1 + 2 * Λ := by linarith only [hΛp]
    have hp : 1 + 2 * Λ ≤ (1 + 2 * Λ) ^ C := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hwT hC1
    have hb : Bterm * (1 + 2 * Λ) ≤ C * (1 + 2 * Λ) ^ C :=
      (mul_le_mul_of_nonneg_left hp hBterm.le).trans
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg (zero_le_one.trans hwT) C))
    exact (hfinite x ht).trans (add_le_add hmain
      (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le))
  have hWeberFinal : ∀ x : Ico K R, (x : ℝ) ≤ Λ →
      |D x - d x| + (1 + (x : ℝ))⁻¹ * |E x - e x| ≤
        C / R * (1 + (x : ℝ)) ^ 3 * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)) := by
    intro x hx
    have hw : 0 ≤ 1 + (x : ℝ) := by linarith only [hK0, x.property.1]
    exact (hvalue x ⟨x.property.1, hx⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCJ hRp.le)
        (pow_nonneg hw 3)) (Real.exp_pos _).le)
  exact ⟨hwindow.1.2.1,
    (by linarith only [hwindow.1.1, hwindow.1.2.2]), hdata.1, D, E, hDK,
    ⟨F, G, (fun _ => ⟨rfl, rfl⟩), hFG⟩,
    ⟨1 / branch n af bf (R - K), one_div_pos.mpr hB,
      normalized_value_origin_limit n af bf K R⟩,
    hfull, hGauss, hcoeffFinal, hSlopeFinal, hWeberFinal⟩

end GiantVortex.Internal
end
