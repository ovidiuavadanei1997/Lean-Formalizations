module

public import GiantVortex.WeberActualRestrictions
public import GiantVortex.PrivateWeightedVolterra
public import GiantVortex.LeftlineModelRowsV1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith

/-! Exact bounded-continuous reflection and actual integral transport from
the positive common carrier to the source negative ray. Actual L1 is produced
before the causal zero region is removed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PerturbationReflection

open WeberActualModelKernel

/-- Literal reflection preserves the sup bound, every pointwise interval
bound, and the genuine positive-infinity to negative-infinity limit. -/
theorem exists_reflected_bcf {X : ℝ} (v : Ici X →ᵇ ℝ) :
    ∃ w : Iic (-X) →ᵇ ℝ,
      (∀ y : Iic (-X), w y = v
        ⟨-(y : ℝ), by change X ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩) ∧
      ‖w‖ ≤ ‖v‖ ∧
      (∀ l u : ℝ, (∀ r : Ici X, l ≤ v r ∧ v r ≤ u) →
        ∀ y : Iic (-X), l ≤ w y ∧ w y ≤ u) ∧
      (∀ L : ℝ, Tendsto (fun r : ℝ => v (projIci X r)) atTop (𝓝 L) →
        Tendsto w (comap (fun y : Iic (-X) => (y : ℝ)) atBot) (𝓝 L)) := by
  have hmaps (y : Iic (-X)) : X ≤ -(y : ℝ) := by
    simpa only [neg_neg] using neg_le_neg y.property
  let flip : C(Iic (-X), Ici X) :=
    ⟨fun y => ⟨-(y : ℝ), hmaps y⟩,
      continuous_subtype_val.neg.subtype_mk hmaps⟩
  let w : Iic (-X) →ᵇ ℝ := v.compContinuous flip
  refine ⟨w, fun _ => rfl, BoundedContinuousFunction.norm_compContinuous_le v flip, ?_, ?_⟩
  · intro l u hb y
    exact hb (flip y)
  · intro L hlim
    have hval : Tendsto (fun y : Iic (-X) => (y : ℝ))
        (comap (fun y : Iic (-X) => (y : ℝ)) atBot) atBot := tendsto_comap
    have hneg := tendsto_neg_atBot_atTop.comp hval
    apply (hlim.comp hneg).congr
    intro y
    have hy : X ≤ -(y : ℝ) := by
      simpa only [neg_neg] using neg_le_neg y.property
    have hp : projIci X (-(y : ℝ)) = flip y := by
      apply Subtype.ext
      exact max_eq_right hy
    change v (projIci X (-(y : ℝ))) = v (flip y)
    rw [hp]

/-- Exact translation and reflection of the literal perturbation integral.
The positive and negative integrands are both proved actually L1 first. -/
theorem shifted_integral_eq_negative {ν κ X : ℝ}
    (hν : 0 < ν) (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hcomp : ∀ x : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x ≤ D x ∧
      0 < D x ∧ D x ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ =>
      (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (v : Ici X →ᵇ ℝ) (w : Iic (-X) →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-X), w y = v
      ⟨-(y : ℝ), by change X ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩)
    (r : Ici X) :
    IntegrableOn (fun t : ℝ => kernel D (-(r : ℝ)) (-(X + t)) *
      clamp q (-(X + t)) * v (projIci X (X + t))) (Ici 0) ∧
    IntegrableOn (fun s : ℝ => kernel D (-(r : ℝ)) s * clamp q s * extendBCF w s)
      (Iic (-(r : ℝ))) ∧
    (∫ t : ℝ in Ici 0, kernel D (-(r : ℝ)) (-(X + t)) *
      clamp q (-(X + t)) * v (projIci X (X + t))) =
      ∫ s : ℝ in Iic (-(r : ℝ)), kernel D (-(r : ℝ)) s * clamp q s * extendBCF w s := by
  have hDpos : ∀ x, 0 < D x := fun x => (hcomp x).2.1
  have hbK : ∀ x ≤ -X, ∀ t ≤ -X,
      ‖kernel D x t‖ ≤ 16 * PrivateWeightedVolterra.weight t := by
    intro x hx t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg D x t)]
    simpa only [PrivateWeightedVolterra.weight, div_eq_mul_inv] using
      kernel_le_weight hν hκone hcut D hcomp
        (ht.trans (neg_le_neg hX)) (hx.trans (neg_le_neg hX))
  have hid : IntegrableOn (PrivateWeightedVolterra.density q) (Iic (-X)) :=
    PrivateWeightedVolterra.density_integrable q hq
  have hg0 := PrivateVolterraOperator.integrand_integrable
    (PrivateWeightedVolterra.weightedKernel_continuous (kernel D) q
      (kernel_joint_continuous D hDpos)) hid
    (PrivateWeightedVolterra.norm_weightedKernel_le (kernel D) q hbK)
    w (⟨-(r : ℝ), neg_le_neg r.property⟩ : Iic (-X))
  let g : ℝ → ℝ := fun s => kernel D (-(r : ℝ)) s * clamp q s * extendBCF w s
  have hg : IntegrableOn g (Iic (-X)) := hg0
  have hgn : IntegrableOn g (Iic (-(r : ℝ))) :=
    hg.mono_set (Iic_subset_Iic.mpr (neg_le_neg r.property))
  have hneg : IntegrableOn (fun s : ℝ => g (-s)) (Ici X) := hg.comp_neg_Ici
  have hshift : IntegrableOn (fun t : ℝ => g (-(X + t))) (Ici 0) :=
    LeftlineModelRowsV1.integrableOn_Ici_add_left X 0
      (by simpa only [add_zero] using hneg)
  have hvalue (t : ℝ) (ht : 0 ≤ t) :
      extendBCF w (-(X + t)) = v (projIci X (X + t)) := by
    have hz : -(X + t) ≤ -X := neg_le_neg (le_add_of_nonneg_right ht)
    have hp : projIci X (X + t) =
        (⟨X + t, le_add_of_nonneg_right ht⟩ : Ici X) :=
      projIci_of_mem (le_add_of_nonneg_right ht)
    simp only [extendBCF, min_eq_left hz]
    rw [hreflect, hp]
    congr 1
    apply Subtype.ext
    exact neg_neg (X + t)
  have hpositive : IntegrableOn (fun t : ℝ =>
      kernel D (-(r : ℝ)) (-(X + t)) * clamp q (-(X + t)) *
        v (projIci X (X + t))) (Ici 0) := by
    apply hshift.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only [g]
    rw [hvalue t ht]
  have htruncate : (∫ s : ℝ in Iic (-X), g s) = ∫ s : ℝ in Iic (-(r : ℝ)), g s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (Iic_subset_Iic.mpr (neg_le_neg r.property))
    intro s hs
    have hrs : -(r : ℝ) < s := lt_of_not_ge hs.2
    dsimp only [g]
    rw [kernel_eq_zero_of_lt D hrs, zero_mul, zero_mul]
  refine ⟨hpositive, hgn, ?_⟩
  calc
    (∫ t : ℝ in Ici 0, kernel D (-(r : ℝ)) (-(X + t)) *
        clamp q (-(X + t)) * v (projIci X (X + t))) =
        ∫ t : ℝ in Ici 0, g (-(X + t)) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      dsimp only [g]
      rw [hvalue t ht]
    _ = ∫ s : ℝ in Ici X, g (-s) := by
      simpa only [add_zero] using
        LeftlineModelRowsV1.integral_Ici_add_left (fun s : ℝ => g (-s)) X 0
    _ = ∫ s : ℝ in Iic (-X), g s := by
      rw [integral_Ici_eq_integral_Ioi]
      exact integral_comp_neg_Ioi X g
    _ = _ := htruncate

/-- A genuine positive-carrier fixed point therefore supplies the exact
negative source equation, with no derivative premise on its reflection. -/
theorem negative_fixedPoint_of_positive {ν κ X : ℝ}
    (hν : 0 < ν) (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hcomp : ∀ x : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x ≤ D x ∧
      0 < D x ∧ D x ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ =>
      (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (v : Ici X →ᵇ ℝ) (w : Iic (-X) →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-X), w y = v
      ⟨-(y : ℝ), by change X ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩)
    (hveq : ∀ r : Ici X, v r = 1 +
      ∫ t : ℝ in Ici 0, kernel D (-(r : ℝ)) (-(X + t)) *
        clamp q (-(X + t)) * v (projIci X (X + t))) :
    ∀ y : Iic (-X), w y = 1 +
      ∫ s : ℝ in Iic (y : ℝ), kernel D y s * clamp q s * extendBCF w s := by
  intro y
  let r : Ici X :=
    ⟨-(y : ℝ), by change X ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩
  have heq := hveq r
  rw [(shifted_integral_eq_negative hν hκone hcut hX D hcomp q hq v w hreflect r).2.2] at heq
  rw [hreflect]
  simpa only [r, neg_neg] using heq

end GiantVortex.PerturbationReflection

end
