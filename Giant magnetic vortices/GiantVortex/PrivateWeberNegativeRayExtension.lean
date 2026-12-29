module

public import GiantVortex.PrivateNegativeRayJoin
public import GiantVortex.PrivateWeberFiniteContinuationExistence
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousOn

/-! Genuine extension of a given raw closed-tail state to its full negative
carrier. The finite arc and its matching first jet are produced in the proof. -/

public section

open Set Real

namespace GiantVortex.PrivateWeberNegativeRayExtension

open PrivateNegativeRayJoin PrivateFiniteLinearExistence
open PrivateWeberFiniteContinuationExistence

@[expose] noncomputable def negativeCut (b : ℝ) (hb : b < 0) (t : ℝ) : Iio (0 : ℝ) :=
  ⟨min t b, lt_of_le_of_lt (min_le_right t b) hb⟩

theorem negativeCut_coe (b : ℝ) (hb : b < 0) (t : ℝ) :
    (negativeCut b hb t : ℝ) = min t b := rfl

theorem negativeCut_of_le (b : ℝ) (hb : b < 0) {t : ℝ} (ht : t ≤ b) :
    negativeCut b hb t = ⟨t, lt_of_le_of_lt ht hb⟩ := by
  apply Subtype.ext
  exact min_eq_left ht

theorem exists_negative_ray_extension (ν c : ℝ) (hc : c < 0)
    (U : C(Iic c, ℝ × ℝ))
    (hU : ∀ x : Iic c,
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t c, min_le_right t c⟩).1)
        (U x).2 (Iic c) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t c, min_le_right t c⟩).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) (Iic c) (x : ℝ)) :
    ∃ V : C(Iio (0 : ℝ), ℝ × ℝ),
      (∀ x : Iic c,
        V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩ = U x) ∧
      ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).1)
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
          (Iic b) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).2)
          (((x : ℝ) ^ 2 / 4 - ν / 2) *
            (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
          (Iic b) (x : ℝ) := by
  let f : ℝ → ℝ × ℝ := fun t => U ⟨min t c, min_le_right t c⟩
  have hf : ∀ t ∈ Iic c,
      HasDerivWithinAt f (weberCoefficient ν t (f t)) (Iic c) t := by
    intro t ht
    have htle : t ≤ c := ht
    simpa only [f, weberCoefficient_apply, min_eq_left htle] using
      (hU ⟨t, htle⟩).1.prodMk (hU ⟨t, htle⟩).2
  obtain ⟨g, hgc, hg⟩ := exists_linear_solution_Icc hc.le
    (weberCoefficient ν) (continuous_weberCoefficient ν) (U ⟨c, le_rfl⟩)
  have hmatch : f c = g c := by
    simpa only [f, min_self] using hgc.symm
  let W : ℝ → ℝ × ℝ := join c f g
  have hW : ∀ t < 0, HasDerivAt W (weberCoefficient ν t (W t)) t :=
    joined_ode_on_negative_ray c hc (fun t z => weberCoefficient ν t z) f g hf hg hmatch
  have hWc : ContinuousOn W (Iio (0 : ℝ)) :=
    fun t ht => (hW t ht).continuousAt.continuousWithinAt
  let V : C(Iio (0 : ℝ), ℝ × ℝ) := ⟨fun x => W (x : ℝ), hWc.domRestrict⟩
  refine ⟨V, ?_, ?_⟩
  · intro x
    have hxle : (x : ℝ) ≤ c := x.property
    change join c f g (x : ℝ) = U x
    rw [join_apply_left c f g hxle]
    change U ⟨min (x : ℝ) c, min_le_right (x : ℝ) c⟩ = U x
    congr 1
    apply Subtype.ext
    exact min_eq_left hxle
  · intro b hb x
    have hxle : (x : ℝ) ≤ b := x.property
    have hxneg : (x : ℝ) < 0 := lt_of_le_of_lt hxle hb
    have hj : HasDerivWithinAt
        (fun t : ℝ => V (negativeCut b hb t))
        (weberCoefficient ν (x : ℝ)
          (V ⟨(x : ℝ), lt_of_le_of_lt hxle hb⟩)) (Iic b) (x : ℝ) := by
      apply (hW (x : ℝ) hxneg).hasDerivWithinAt.congr_of_mem ?_ x.property
      intro t ht
      have htle : t ≤ b := ht
      change W (min t b) = W t
      rw [min_eq_left htle]
    constructor
    · simpa only [Function.comp_def, weberCoefficient_apply, ContinuousLinearMap.coe_fst'] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (x : ℝ) hj
    · simpa only [Function.comp_def, weberCoefficient_apply, ContinuousLinearMap.coe_snd'] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (x : ℝ) hj

end GiantVortex.PrivateWeberNegativeRayExtension

end
