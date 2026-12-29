module

public import GiantVortex.LeftlinePerturbedModelStateFamilyV1
public import GiantVortex.LeftlineModelPositionFamilyV1
public import GiantVortex.LeftlineScalarDefectVariableCoefficientContinuityV1
public import GiantVortex.LeftlineInterfaceScalarDefectBoundsV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual interface scalar states in the Weber coordinate. The only source
input is compact closure of the parameter set inside the valid beta subtype.
All common model, potential and perturbation inputs are produced below. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.InterfaceScaledStateFamily

open WeberActualModelKernel PrivateWeberModelKernel

/-- A single tail carries jointly continuous, coefficient-one normalized
positive scalar states for every beta in J and every source coefficient
j between one and three, with both actual closed-ray ODE jets. -/
theorem exists_common_interface_scaled_state_family
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ X : ℝ, 2 ≤ X ∧
      ∃ D E : (J × Icc (1 : ℝ) 3) → C(Iic (-X), ℝ),
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-X) => D p.1 p.2) ∧
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-X) => E p.1 p.2) ∧
        ∀ a : J × Icc (1 : ℝ) 3,
          (∀ x : Iic (-X),
            HasDerivWithinAt (clamp (D a)) (E a x) (Iic (-X)) (x : ℝ) ∧
            HasDerivWithinAt (clamp (E a))
              ((((x : ℝ) ^ 2 / 4 - Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) / 2) +
                (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))⁻¹ *
                  ((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2
                      ((x : ℝ) / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 -
                    (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
                      ((x : ℝ) / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 +
                    (a.2 : ℝ) * (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
                      (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1
                        ((x : ℝ) / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2)) *
                  D a x) (Iic (-X)) (x : ℝ)) ∧
          Tendsto (fun x : Iic (-X) =>
            D a x / weight (Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ))) x)
            (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ x : Iic (-X), 0 < D a x ∧
            (10 / 21 : ℝ) * weight (Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ))) x ≤ D a x ∧
            D a x ≤ (12 / 7 : ℝ) * weight (Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ))) x) := by
  obtain ⟨b, _, hb, _, _, hlower⟩ := InterfaceParameterWindow.exists_common_bounds J hJ
  let νlo : ℝ := Real.sqrt (min b 1)
  have hbmin : 0 < min b 1 := lt_min hb (by norm_num)
  have hνlo : 0 < νlo := Real.sqrt_pos.mpr hbmin
  have hwindow : νlo ≤ 2 := by
    calc
      νlo ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_right b 1)
      _ = 1 := Real.sqrt_one
      _ ≤ 2 := by norm_num
  let ν : J × Icc (1 : ℝ) 3 → ℝ :=
    fun a => Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ))
  have hνcont : Continuous ν := Real.continuous_sqrt.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  have hν (a : J × Icc (1 : ℝ) 3) : 0 < ν a :=
    Real.sqrt_pos.mpr (a.1 : Ioo (0 : ℝ) 4).property.1
  have hνmem (a : J × Icc (1 : ℝ) 3) : ν a ∈ Icc νlo 2 := by
    constructor
    · exact Real.sqrt_le_sqrt
        ((min_le_left b 1).trans (hlower a.1 (subset_closure a.1.property)))
    · calc
        ν a ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (a.1 : Ioo (0 : ℝ) 4).property.2.le
        _ = 2 := by
          apply (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4)
            (by norm_num : (0 : ℝ) ≤ 2)).2
          norm_num
  let μ : J × Icc (1 : ℝ) 3 → Icc νlo 2 := fun a => ⟨ν a, hνmem a⟩
  have hμ : Continuous μ := hνcont.subtype_mk _
  obtain ⟨κ, hκ, hcut, hsmall, _⟩ :=
    LeftlineModelFixedPointFamilyV1.exists_common_model_cutoff νlo 2 hνlo hwindow
  obtain ⟨Dmodel, hDmodel, hmodel⟩ :=
    LeftlineModelPositionFamilyV1.exists_jointly_continuous_normalized_model_positions
      hνlo hwindow hκ hcut hsmall
  let D0 : (J × Icc (1 : ℝ) 3) → C(Iic (-κ), ℝ) := fun a => Dmodel (μ a)
  have hD0 : Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-κ) => D0 p.1 p.2) :=
    hDmodel.comp ((hμ.comp continuous_fst).prodMk continuous_snd)
  have hcomp (a : J × Icc (1 : ℝ) 3) (z : Iic (-κ)) :
      (5 / 7 : ℝ) * weight (ν a) z ≤ D0 a z ∧
      0 < D0 a z ∧ D0 a z ≤ (9 / 7 : ℝ) * weight (ν a) z := by
    have hz := (hmodel (μ a)).2.2 z
    exact ⟨hz.2.1, hz.1, hz.2.2⟩
  have hbase (a : J × Icc (1 : ℝ) 3) : ∃ E0 : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp (D0 a)) (E0 x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E0)
          (((x : ℝ) ^ 2 / 4 - ν a / 2) * D0 a x) (Iic (-κ)) (x : ℝ)) ∧
      Tendsto (fun x : Iic (-κ) => D0 a x / weight (ν a) x)
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    obtain ⟨E0, hjets⟩ := (hmodel (μ a)).1
    exact ⟨E0, hjets, (hmodel (μ a)).2.1⟩
  let q : (J × Icc (1 : ℝ) 3) → ℝ → ℝ := fun a x =>
    (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))⁻¹ *
      ((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2
          (x / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 -
        (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
          (x / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 +
        (a.2 : ℝ) * (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
          (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1
            (x / Real.sqrt (2 * Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2)
  have hq : Continuous (fun p : (J × Icc (1 : ℝ) 3) × ℝ => q p.1 p.2) :=
    (LeftlineScalarDefectVariableCoefficientContinuityV1.rescaled_scalar_defect_all_joint_continuous
      J hJ).comp ((continuous_fst.fst.prodMk
        (continuous_subtype_val.comp continuous_fst.snd)).prodMk continuous_snd)
  obtain ⟨c, hc, Q, hQ, hgauss⟩ :=
    LeftlineInterfaceScalarDefect.exists_uniform_rescaled_scalar_defect_gaussian_bound J hJ
  have hcutν (a : J × Icc (1 : ℝ) 3) : 2 * ν a ≤ κ ^ 2 :=
    (mul_le_mul_of_nonneg_left (hνmem a).2 (by norm_num)).trans hcut
  have hg (a : J × Icc (1 : ℝ) 3) (z : ℝ) (hz : z ≤ -2) :
      |q a z| ≤ Q * exp (-c * z ^ 2) := by
    apply hgauss a.1 a.1.property a.2 _ z hz
    rw [abs_of_nonneg (show 0 ≤ (a.2 : ℝ) by linarith only [a.2.property.1])]
    exact a.2.property.2
  obtain ⟨X, htwo, _, _, D, E, hD, hE, hstate⟩ :=
    PerturbedModelStateFamily.exists_jointly_continuous_perturbed_state_family
      ν hνcont hν hκ hcutν D0 hD0 hcomp hbase q hq hQ.le hc hg 2
  exact ⟨X, htwo, D, E, hD, hE, hstate⟩

end GiantVortex.InterfaceScaledStateFamily

end
