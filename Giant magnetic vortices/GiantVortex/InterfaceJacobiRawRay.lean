module

public import GiantVortex.InterfaceJacobiMatrix
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.Lattice

/-! Ordinary raw Jacobi states on an actual typed closed ray. Membership
requires only the literal interior state ODE and the two position limits.
The continuous-map carrier supplies continuity through the cutoff. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceJacobiRawRay

local notation "E" => (Fin 4 → ℝ)

/-- The whole value-only raw class, as a submodule on its actual ray.
The real clamp is used only for interior derivatives and limits at infinity;
no ordinary derivative at the cutoff or equation to its left is required. -/
@[expose] noncomputable def rawRay (β : Set.Ioo (0 : ℝ) 4) (S : ℝ) :
    Submodule ℝ C(Ici S, E) where
  carrier := {Z |
    (∀ (y : ℝ) (hy : S < y),
      HasDerivAt (fun t : ℝ => Z (projIci S t))
        (InterfaceJacobiMatrix.field β y (Z ⟨y, hy.le⟩)) y) ∧
    Tendsto (fun t : ℝ => Z (projIci S t) 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => Z (projIci S t) 1) atTop (𝓝 0)}
  zero_mem' := by
    refine ⟨?_, tendsto_const_nhds, tendsto_const_nhds⟩
    intro y hy
    change HasDerivAt (fun _ : ℝ => (0 : E))
      (InterfaceJacobiMatrix.field β y 0) y
    simpa only [map_zero] using hasDerivAt_const y (0 : E)
  add_mem' := by
    intro Z W hZ hW
    rcases hZ with ⟨hDZ, hZ0, hZ1⟩
    rcases hW with ⟨hDW, hW0, hW1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      change HasDerivAt (fun t : ℝ => Z (projIci S t) + W (projIci S t))
        (InterfaceJacobiMatrix.field β y (Z ⟨y, hy.le⟩ + W ⟨y, hy.le⟩)) y
      rw [map_add]
      exact (hDZ y hy).add (hDW y hy)
    · change Tendsto (fun t : ℝ => Z (projIci S t) 0 + W (projIci S t) 0)
        atTop (𝓝 0)
      simpa only [zero_add] using hZ0.add hW0
    · change Tendsto (fun t : ℝ => Z (projIci S t) 1 + W (projIci S t) 1)
        atTop (𝓝 0)
      simpa only [zero_add] using hZ1.add hW1
  smul_mem' := by
    intro c Z hZ
    rcases hZ with ⟨hDZ, hZ0, hZ1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      change HasDerivAt (fun t : ℝ => c • Z (projIci S t))
        (InterfaceJacobiMatrix.field β y (c • Z ⟨y, hy.le⟩)) y
      rw [map_smul]
      exact (hDZ y hy).const_smul c
    · change Tendsto (fun t : ℝ => c * Z (projIci S t) 0) atTop (𝓝 0)
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (𝓝 c)).mul hZ0
    · change Tendsto (fun t : ℝ => c * Z (projIci S t) 1) atTop (𝓝 0)
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (𝓝 c)).mul hZ1

/-- Complete literal membership, with no boundedness, derivative limit,
extension, integral representation or selected solution in the carrier. -/
theorem mem_rawRay_iff (β : Set.Ioo (0 : ℝ) 4) (S : ℝ) (Z : C(Ici S, E)) :
    Z ∈ rawRay β S ↔
      (∀ (y : ℝ) (hy : S < y),
        HasDerivAt (fun t : ℝ => Z (projIci S t))
          (InterfaceJacobiMatrix.field β y (Z ⟨y, hy.le⟩)) y) ∧
      Tendsto (fun t : ℝ => Z (projIci S t) 0) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => Z (projIci S t) 1) atTop (𝓝 0) := Iff.rfl

/-- Literal restriction of an ambient state known continuous only on the ray.
Its values outside the ray are irrelevant. -/
@[expose] def restrictReal {S : ℝ} (f : ℝ → E) (hf : ContinuousOn f (Ici S)) :
    C(Ici S, E) :=
  ⟨fun y => f (y : ℝ), hf.domRestrict⟩

theorem restrictReal_apply {S : ℝ} (f : ℝ → E) (hf : ContinuousOn f (Ici S))
    (y : Ici S) : restrictReal f hf y = f (y : ℝ) := rfl

private theorem restrictReal_eventuallyEq {S y : ℝ} (f : ℝ → E)
    (hf : ContinuousOn f (Ici S)) (hy : S < y) :
    (fun t : ℝ => restrictReal f hf (projIci S t)) =ᶠ[𝓝 y] f := by
  filter_upwards [Ici_mem_nhds hy] with t ht
  rw [projIci_of_mem ht]
  rfl

private theorem restrictReal_eventuallyEq_atTop {S : ℝ} (f : ℝ → E)
    (hf : ContinuousOn f (Ici S)) :
    (fun t : ℝ => restrictReal f hf (projIci S t)) =ᶠ[atTop] f := by
  filter_upwards [eventually_ge_atTop S] with t ht
  rw [projIci_of_mem ht]
  rfl

/-- An arbitrary ambient function belongs after restriction exactly when it
satisfies the actual interior ODE and the two value limits. In particular,
this equivalence imposes no regularity or agreement before the cutoff. -/
theorem restrictReal_mem_iff {β : Set.Ioo (0 : ℝ) 4} {S : ℝ}
    (f : ℝ → E) (hf : ContinuousOn f (Ici S)) :
    restrictReal f hf ∈ rawRay β S ↔
      (∀ (y : ℝ), S < y →
        HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y) ∧
      Tendsto (fun t : ℝ => f t 0) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => f t 1) atTop (𝓝 0) := by
  have h0 : (fun t : ℝ => restrictReal f hf (projIci S t) 0) =ᶠ[atTop]
      (fun t : ℝ => f t 0) := by
    filter_upwards [restrictReal_eventuallyEq_atTop f hf] with t ht
    exact congrFun ht 0
  have h1 : (fun t : ℝ => restrictReal f hf (projIci S t) 1) =ᶠ[atTop]
      (fun t : ℝ => f t 1) := by
    filter_upwards [restrictReal_eventuallyEq_atTop f hf] with t ht
    exact congrFun ht 1
  rw [mem_rawRay_iff]
  constructor
  · rintro ⟨hD, hL0, hL1⟩
    refine ⟨?_, (tendsto_congr' h0).mp hL0, (tendsto_congr' h1).mp hL1⟩
    intro y hy
    exact (hD y hy).congr_of_eventuallyEq (restrictReal_eventuallyEq f hf hy).symm
  · rintro ⟨hD, hL0, hL1⟩
    refine ⟨?_, (tendsto_congr' h0).mpr hL0, (tendsto_congr' h1).mpr hL1⟩
    intro y hy
    exact (hD y hy).congr_of_eventuallyEq (restrictReal_eventuallyEq f hf hy)

/-- Equality of the typed restrictions is exactly equality on the closed
ray. There is no whole-real-line equality conclusion. -/
theorem restrictReal_eq_iff {S : ℝ} (f g : ℝ → E)
    (hf : ContinuousOn f (Ici S)) (hg : ContinuousOn g (Ici S)) :
    restrictReal f hf = restrictReal g hg ↔ EqOn f g (Ici S) := by
  constructor
  · intro h y hy
    exact congrArg (fun Z : C(Ici S, E) => Z ⟨y, hy⟩) h
  · intro h
    exact ContinuousMap.ext (fun y => h y.property)

/-- Actual restriction to a later closed ray. -/
@[expose] def restrictRay {S T : ℝ} (hST : S ≤ T) (Z : C(Ici S, E)) :
    C(Ici T, E) :=
  ⟨fun y => Z ⟨(y : ℝ), hST.trans y.property⟩,
    Z.continuous.comp (continuous_subtype_val.subtype_mk
      (fun y : Ici T => hST.trans y.property))⟩

theorem restrictRay_apply {S T : ℝ} (hST : S ≤ T) (Z : C(Ici S, E))
    (y : Ici T) : restrictRay hST Z y = Z ⟨(y : ℝ), hST.trans y.property⟩ := rfl

private theorem restrictRay_eventuallyEq {S T y : ℝ} (hST : S ≤ T)
    (Z : C(Ici S, E)) (hy : T < y) :
    (fun t : ℝ => restrictRay hST Z (projIci T t)) =ᶠ[𝓝 y]
      (fun t : ℝ => Z (projIci S t)) := by
  filter_upwards [Ici_mem_nhds hy] with t ht
  rw [projIci_of_mem ht, projIci_of_mem (hST.trans ht)]
  rfl

private theorem restrictRay_eventuallyEq_atTop {S T : ℝ} (hST : S ≤ T)
    (Z : C(Ici S, E)) :
    (fun t : ℝ => restrictRay hST Z (projIci T t)) =ᶠ[atTop]
      (fun t : ℝ => Z (projIci S t)) := by
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [projIci_of_mem ht, projIci_of_mem (hST.trans ht)]
  rfl

/-- Restriction preserves the entire raw class without a bound or a
weighted representation premise. -/
theorem restrictRay_mem {β : Set.Ioo (0 : ℝ) 4} {S T : ℝ} (hST : S ≤ T)
    {Z : C(Ici S, E)} (hZ : Z ∈ rawRay β S) :
    restrictRay hST Z ∈ rawRay β T := by
  rcases (mem_rawRay_iff β S Z).mp hZ with ⟨hD, hL0, hL1⟩
  have h0 : (fun t : ℝ => restrictRay hST Z (projIci T t) 0) =ᶠ[atTop]
      (fun t : ℝ => Z (projIci S t) 0) := by
    filter_upwards [restrictRay_eventuallyEq_atTop hST Z] with t ht
    exact congrFun ht 0
  have h1 : (fun t : ℝ => restrictRay hST Z (projIci T t) 1) =ᶠ[atTop]
      (fun t : ℝ => Z (projIci S t) 1) := by
    filter_upwards [restrictRay_eventuallyEq_atTop hST Z] with t ht
    exact congrFun ht 1
  refine (mem_rawRay_iff β T (restrictRay hST Z)).mpr
    ⟨?_, (tendsto_congr' h0).mpr hL0, (tendsto_congr' h1).mpr hL1⟩
  intro y hy
  exact (hD y (hST.trans_lt hy)).congr_of_eventuallyEq
    (restrictRay_eventuallyEq hST Z hy)

/-- The literal later-ray restriction as a real-linear map of raw modules.
Bijectivity, evaluation injectivity and dimension are later theorems. -/
@[expose] def restrictMap (β : Set.Ioo (0 : ℝ) 4) {S T : ℝ} (hST : S ≤ T) :
    rawRay β S →ₗ[ℝ] rawRay β T where
  toFun Z := ⟨restrictRay hST Z.val, restrictRay_mem hST Z.property⟩
  map_add' _ _ := by
    apply Subtype.ext
    exact ContinuousMap.ext (fun _ => rfl)
  map_smul' _ _ := by
    apply Subtype.ext
    exact ContinuousMap.ext (fun _ => rfl)

theorem restrictMap_apply (β : Set.Ioo (0 : ℝ) 4) {S T : ℝ} (hST : S ≤ T)
    (Z : rawRay β S) (y : Ici T) :
    (restrictMap β hST Z).val y = Z.val ⟨(y : ℝ), hST.trans y.property⟩ := rfl

theorem restrictMap_self (β : Set.Ioo (0 : ℝ) 4) (S : ℝ) (Z : rawRay β S) :
    restrictMap β (le_refl S) Z = Z := by
  apply Subtype.ext
  exact ContinuousMap.ext (fun _ => rfl)

theorem restrictMap_trans (β : Set.Ioo (0 : ℝ) 4) {S T U : ℝ}
    (hST : S ≤ T) (hTU : T ≤ U) (Z : rawRay β S) :
    restrictMap β hTU (restrictMap β hST Z) = restrictMap β (hST.trans hTU) Z := by
  apply Subtype.ext
  exact ContinuousMap.ext (fun _ => rfl)

end GiantVortex.InterfaceJacobiRawRay

end
