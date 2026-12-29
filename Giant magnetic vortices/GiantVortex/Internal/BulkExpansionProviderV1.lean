module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.CoreCaccioppoliV1
import GiantVortex.Frozen.ExactReducedDensitiesV1
import GiantVortex.RadialCorePotentialMass
import GiantVortex.RadialScalarCapBound
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
open Set MeasureTheory
namespace GiantVortex.Internal

-- Subtract the same constant background before bounding either integral.
private theorem nine_bulk_bound {R M β : ℝ} (hMR : M < R) {d F : ℝ → ℝ}
    (hi : IntegrableOn (fun y => (R + y) * d y) (Ioi (-R)))
    (hf : IntegrableOn F (Ioc 0 (R - M)))
    (hp : ∀ y ∈ Ioc (-R) (-M), |(R + y) * d y - β / 2 * (R + y)| ≤ 4 * F (R + y)) :
    |(∫ y in Ioc (-R) (-M), (R + y) * d y) - β / 4 * (R - M)^2| ≤
      4 * ∫ u in Ioc 0 (R - M), F u := by
  have he : (fun y : ℝ => R + y) ⁻¹' Ioc 0 (R - M) = Ioc (-R) (-M) := by
    ext y
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  have hm := measurePreserving_add_left (volume : Measure ℝ) R
  have ht := measurableEmbedding_addLeft R
  have hbg : IntegrableOn (fun u : ℝ => β / 2 * u) (Ioc 0 (R - M)) :=
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 (R - M)).1
  have hbi := (hm.integrableOn_comp_preimage ht).mpr hbg
  have hfi := (hm.integrableOn_comp_preimage ht).mpr hf
  have hb := hm.setIntegral_preimage_emb ht (fun u : ℝ => β / 2 * u) (Ioc 0 (R - M))
  have hfg := hm.setIntegral_preimage_emb ht F (Ioc 0 (R - M))
  simp only [he, Function.comp_def] at hbi hfi hb hfg
  rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hMR.le),
    intervalIntegral.integral_const_mul, integral_id] at hb
  have hval : (∫ y in Ioc (-R) (-M), β / 2 * (R + y)) = β / 4 * (R - M)^2 := by
    rw [hb]
    ring
  rw [← hval, ← integral_sub (hi.mono_set Ioc_subset_Ioi_self) hbi,
    ← hfg, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hfi.const_mul 4)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simpa only [Real.norm_eq_abs] using hp y hy

private theorem nine_bulk_point {u β p q f : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ β) (hb4 : β ≤ 4)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |u * (p + β / 2 * (1 - f^2)^2) - β / 2 * u| ≤ 4 * (u * (p + q + f^2)) := by
  obtain ⟨hl, hh⟩ := RadialDensity.potential_background_bounds hb hf hf1
  have hw := mul_le_mul_of_nonneg_right hb4 (sq_nonneg f)
  rw [mul_comm (β / 2) u, ← mul_sub, abs_mul, abs_of_nonneg hu, mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ hu
  exact abs_le.mpr ⟨by linarith only [hw, hl, hp, hq], by linarith only [hp, hq, hh, sq_nonneg f]⟩

private theorem nine_bulk_integrable {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U) (t : ℝ) :
    IntegrableOn (fun u => u * ((deriv U.1 u)^2 +
      ((n : ℝ) / u * U.2 u)^2 * (U.1 u)^2 + (U.1 u)^2)) (Ioc 0 t) := by
  have hi := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, hK, hC, _⟩ := hi
  refine (((hK.add hC).mono_set Ioc_subset_Ioi_self).add
    (RadialCore.scalar_weighted_square_integrable (r := t) hU)).congr_fun ?_ measurableSet_Ioc
  intro u hu
  have hu0 := hu.1.ne'
  dsimp only [Pi.add_apply]
  field_simp

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem bulk_expansion_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ c : ℝ, 0 < c ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * h y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * j y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) :=
by
  intro J hJ hJo
  obtain ⟨c, _, hc, _, hall⟩ :=
    core_caccioppoli J hJ hJo (1/2) (by norm_num) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro A
  obtain ⟨C, hC, N, hN, estimates⟩ := hall A
  refine ⟨4 * C, by positivity, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ h j M hM hMA
  obtain ⟨hMR, hcore⟩ := (estimates β hβ n hn U hU hmin).2 M hM hMA
  obtain ⟨S, _, _, _, hS, hhi, hji, _⟩ :=
    (exact_reduced_densities β).1 n (by omega) U hU hmin
  have he : S = R := hS (hN.trans hn)
  rw [he] at hhi hji
  let F := fun u => u * ((deriv U.1 u)^2 + ((n : ℝ) / u * U.2 u)^2 * (U.1 u)^2 + (U.1 u)^2)
  have hi : IntegrableOn F (Ioc 0 (R - M)) := nine_bulk_integrable hU _
  have bound : 4 * (∫ u in Ioc 0 (R - M), F u) ≤
      4*C + 4*C * R * Real.exp (-c * M^2) := by
    refine (mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    exact le_of_eq (by ring)
  refine ⟨hMR, (nine_bulk_bound hMR (d := h) hhi hi ?_).trans bound,
    (nine_bulk_bound hMR (d := j) hji hi ?_).trans bound⟩
  · intro y hy
    have hu : 0 < R + y := by linarith only [hy.1]
    dsimp only [h, Φ, F]
    rw [deriv_comp_const_add]
    exact nine_bulk_point hu.le β.property.1.le β.property.2.le (hU.2.2.2.1 _ hu).1
      (RadialCap.scalar_le_one_of_minimum β.property.1 hU hmin _ hu)
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro y hy
    have hu : 0 < R + y := by linarith only [hy.1]
    dsimp only [j, Γ, Φ, F]
    rw [add_comm ((deriv U.1 (R + y))^2) _]
    exact nine_bulk_point hu.le β.property.1.le β.property.2.le (hU.2.2.2.1 _ hu).1
      (RadialCap.scalar_le_one_of_minimum β.property.1 hU hmin _ hu)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end GiantVortex.Internal
end
