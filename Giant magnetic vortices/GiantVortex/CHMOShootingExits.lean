module

public import GiantVortex.CHMOFiniteEventOpen
public import GiantVortex.CHMOZeroGauge
public import GiantVortex.CHMOZeroScalarLeading
public import GiantVortex.CHMOArcNegativeNonreturn
public import GiantVortex.ShootingTopology
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual open shooting event sets and a positive parameter outside both

The lower region is strict scalar negativity. The upper region is strict
positivity of the scalar, its velocity, and its acceleration factor. The
positive-axis sets are literal finite events attached to actual left germs.

Their nonemptiness uses the actual zero-gauge comparison and the actual
zero-scalar-leading germ. Disjointness uses actual common-cutoff rebasing,
finite-arc uniqueness, negative nonreturn and upper-region invariance.
Connectedness then produces a parameter with neither finite event. No
global continuation or normal-endpoint conclusion is asserted here.
-/

public section

open Set Filter Metric
open scoped Topology

namespace GiantVortex.CHMOShootingExits

open CHMO CHMOIVP CHMOFiniteStateArc CHMOFiniteEvent CHMOFiniteEventOpen

/-- The literal strict lower scalar region. -/
@[expose] def lowerRegion : Set (Fin 4 → ℝ) := {z | z 0 < 0}

/-- The literal strict increasing upper scalar region. -/
@[expose] def upperRegion : Set (Fin 4 → ℝ) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 0 ^ 2 - 1 + z 2 ^ 2}

/-- Positive normalized gauge parameters admitting an actual lower event. -/
@[expose] def lowerExitSet (κ : ℝ) (α : Ioo (0 : ℝ) 2) : Set ℝ :=
  {G | 0 < G ∧ HasFiniteEvent κ α (-1) G lowerRegion}

/-- Positive normalized gauge parameters admitting an actual upper event. -/
@[expose] def upperExitSet (κ : ℝ) (α : Ioo (0 : ℝ) 2) : Set ℝ :=
  {G | 0 < G ∧ HasFiniteEvent κ α (-1) G upperRegion}

theorem isOpen_lowerRegion : IsOpen lowerRegion :=
  isOpen_lt (continuous_apply 0) continuous_const

theorem isOpen_upperRegion : IsOpen upperRegion := by
  have h₀ : Continuous (fun z : Fin 4 → ℝ => z 0) := continuous_apply 0
  have h₁ : Continuous (fun z : Fin 4 → ℝ => z 1) := continuous_apply 1
  have h₂ : Continuous (fun z : Fin 4 → ℝ => z 2) := continuous_apply 2
  exact (isOpen_lt continuous_const h₀).inter
    ((isOpen_lt continuous_const h₁).inter
      (isOpen_lt continuous_const (((h₀.pow 2).sub continuous_const).add (h₂.pow 2))))

theorem isOpen_lowerExitSet (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) : IsOpen (lowerExitSet κ α) := by
  have h := (isOpen_hasFiniteEvent κ α hα lowerRegion isOpen_lowerRegion).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun G : ℝ => ((-1 : ℝ), G)))
  exact isOpen_Ioi.inter h

theorem isOpen_upperExitSet (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) : IsOpen (upperExitSet κ α) := by
  have h := (isOpen_hasFiniteEvent κ α hα upperRegion isOpen_upperRegion).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun G : ℝ => ((-1 : ℝ), G)))
  exact isOpen_Ioi.inter h

/-- The actual zero-gauge branch has a strict negative event. The explicit
point exp(αX)=3 is beyond its transverse zero exp(αX)=2. -/
theorem zeroGauge_lower_event (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) : HasFiniteEvent κ α (-1) 0 lowerRegion := by
  let X : ℝ := Real.log 3 / (α : ℝ)
  have he : Real.exp ((α : ℝ) * X) = 3 := by
    dsimp only [X]
    rw [mul_div_cancel₀ _ (ne_of_gt α.property.1), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  apply hasFiniteEvent_of_cutoff_mem (zeroGaugeScalar_isLeftGerm κ X α hα)
  change zeroGaugeScalar α X < 0
  norm_num only [zeroGaugeScalar, he]

/-- Openness at the explicit G=0 lower event supplies an actual strictly
positive gauge parameter with the same finite lower event. -/
theorem lowerExitSet_nonempty (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) : (lowerExitSet κ α).Nonempty := by
  have hopen : IsOpen {G : ℝ | HasFiniteEvent κ α (-1) G lowerRegion} :=
    (isOpen_hasFiniteEvent κ α hα lowerRegion isOpen_lowerRegion).preimage
      (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (zeroGauge_lower_event κ α hα)
  have hG : 0 < ε / 2 := by linarith only [hε]
  refine ⟨ε / 2, hG, hball ?_⟩
  change dist (ε / 2) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos hG]
  linarith only [hε]

/-- A genuinely constructed F=0,G=1 germ is already in the strict upper
region at its actual cutoff and hence has an actual finite upper event. -/
theorem zeroScalarLeading_upper_event (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) :
    HasFiniteEvent κ α 0 1 upperRegion := by
  obtain ⟨X, _, hgerms⟩ := exists_negative_cutoff_leftGerms κ 4 α hα (by norm_num)
  obtain ⟨Ψ, A, hg⟩ := hgerms 0 1 (by norm_num)
  obtain ⟨hΨ, hv⟩ := zero_scalar_leading_positive_at_cutoff α hα hκ (by norm_num) hg
  apply hasFiniteEvent_of_cutoff_mem hg
  change 0 < Ψ X ∧ 0 < deriv Ψ X ∧ 0 < Ψ X ^ 2 - 1 + A X ^ 2
  refine ⟨by linarith only [hΨ], hv, ?_⟩
  nlinarith [sq_nonneg (A X)]

/-- Openness near F=0 at G=1 gives a negative-F upper event. Actual common
translation normalizes this same witness to F=−1 with positive new G. -/
theorem upperExitSet_nonempty (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) :
    (upperExitSet κ α).Nonempty := by
  have hopen : IsOpen {F : ℝ | HasFiniteEvent κ α F 1 upperRegion} :=
    (isOpen_hasFiniteEvent κ α hα upperRegion isOpen_upperRegion).preimage
      (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0
    (zeroScalarLeading_upper_event κ α hκ hα)
  have hF : -ε / 2 < 0 := by linarith only [hε]
  have hevent : HasFiniteEvent κ α (-ε / 2) 1 upperRegion := by
    apply hball
    change dist (-ε / 2) (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_neg hF]
    linarith only [hε]
  refine ⟨Real.exp (normalizingTranslation α (-ε / 2)), Real.exp_pos _, ?_⟩
  simpa only [one_mul] using hevent.normalize_negative_scalar hF

private theorem common_finite_event_arc {κ X : ℝ} {Ψ A : ℝ → ℝ}
    {O₁ O₂ : Set (Fin 4 → ℝ)}
    (h₁ : HasFiniteEventFrom κ X Ψ A O₁) (h₂ : HasFiniteEventFrom κ X Ψ A O₂) :
    ∃ T > (0 : ℝ), ∃ Y : ℝ → (Fin 4 → ℝ), IsStateArc κ 0 T Y ∧
      Y 0 = state Ψ A X ∧
      (∃ s ∈ Icc 0 T, Y s ∈ O₁) ∧ ∃ t ∈ Icc 0 T, Y t ∈ O₂ := by
  obtain ⟨T₁, Y₁, hT₁, hY₁, hzero₁, s, hs, hsO⟩ := h₁
  obtain ⟨T₂, Y₂, hT₂, hY₂, hzero₂, t, ht, htO⟩ := h₂
  rcases le_total T₁ T₂ with hT | hT
  · have hsub : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := fun _ hu => ⟨hu.1, hu.2.trans hT⟩
    have heq := stateArc_unique κ 0 T₁ 0 Y₁ Y₂ ⟨le_rfl, hT₁.le⟩ hY₁
      (stateArc_restrict hY₂ hsub) (hzero₁.trans hzero₂.symm)
    refine ⟨T₂, hT₂, Y₂, hY₂, hzero₂, ⟨s, hsub hs, ?_⟩, t, ht, htO⟩
    rwa [← heq hs]
  · have hsub : Icc (0 : ℝ) T₂ ⊆ Icc 0 T₁ := fun _ hu => ⟨hu.1, hu.2.trans hT⟩
    have heq := stateArc_unique κ 0 T₂ 0 Y₂ Y₁ ⟨le_rfl, hT₂.le⟩ hY₂
      (stateArc_restrict hY₁ hsub) (hzero₂.trans hzero₁.symm)
    refine ⟨T₁, hT₁, Y₁, hY₁, hzero₁, ⟨s, hs, hsO⟩, t, hsub ht, ?_⟩
    rwa [← heq ht]

/-- Lower and upper events are incompatible for an actual positive-gauge
left germ. Both supplied witnesses are rebased to one genuine common germ
and compared on one actual finite arc using endpoint-aware IVP uniqueness. -/
theorem disjoint_lower_upperExitSet (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) :
    Disjoint (lowerExitSet κ α) (upperExitSet κ α) := by
  apply Set.disjoint_left.mpr
  intro G hminus hplus
  obtain ⟨hG, X₁, Ψ₁, A₁, hg₁, he₁⟩ := hminus
  obtain ⟨_, X₂, Ψ₂, A₂, hg₂, he₂⟩ := hplus
  let X : ℝ := min X₁ X₂
  have hg : IsLeftGerm κ X α (-1) G Ψ₁ A₁ :=
    leftGerm_restrict hg₁ (min_le_left _ _)
  have hbase₁ : HasFiniteEventFrom κ X Ψ₁ A₁ lowerRegion :=
    finiteEventFrom_rebase α hα hg₁ hg (min_le_left _ _) he₁
  have hbase₂ : HasFiniteEventFrom κ X Ψ₁ A₁ upperRegion :=
    finiteEventFrom_rebase α hα hg₂ hg (min_le_right _ _) he₂
  obtain ⟨T, hT, Y, hY, hzero, ⟨s, hs, hsneg⟩, t, ht, htupper⟩ :=
    common_finite_event_arc hbase₁ hbase₂
  change Y s 0 < 0 at hsneg
  change 0 < Y t 0 ∧ 0 < Y t 1 ∧ 0 < Y t 0 ^ 2 - 1 + Y t 2 ^ 2 at htupper
  rcases lt_or_ge s t with hst | hts
  · have hnegative := scalar_negative_nonreturn_of_leftGerm_stateArc α hκ hG hg hY
      hzero hs.1 hst ht.2 hsneg
    exact hnegative.not_ge htupper.1.le
  · have hseed := gauge_positive_at_cutoff_of_leftGerm α hG hg
    have hseedY : 0 < Y 0 2 ∧ 0 < Y 0 3 := by
      rw [hzero]
      exact hseed
    have hgp := gauge_quadrant_of_stateArc hY hseedY.1 hseedY.2 t ht
    have hrestriction : IsStateArc κ t T Y :=
      stateArc_restrict hY (fun _ hu => ⟨ht.1.trans hu.1, hu.2⟩)
    have hupper := upper_region_of_stateArc hrestriction hgp.1 hgp.2
      htupper.1 htupper.2.1 htupper.2.2 s ⟨hts, hs.2⟩
    exact hsneg.not_ge hupper.1.le

/-- The actual two open, nonempty, disjoint positive-axis event sets leave
an actual positive normalized gauge parameter in neither set. This is only
the shooting separation step, before global non-exit continuation. -/
theorem exists_positive_parameter_outside_exits (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) :
    ∃ G : ℝ, 0 < G ∧ G ∉ lowerExitSet κ α ∧ G ∉ upperExitSet κ α := by
  have hupper : (Ioi (0 : ℝ) ∩ upperExitSet κ α).Nonempty := by
    obtain ⟨G, hG⟩ := upperExitSet_nonempty κ α hκ hα
    exact ⟨G, hG.1, hG⟩
  have hlower : (Ioi (0 : ℝ) ∩ lowerExitSet κ α).Nonempty := by
    obtain ⟨G, hG⟩ := lowerExitSet_nonempty κ α hα
    exact ⟨G, hG.1, hG⟩
  obtain ⟨G, hG, hplus, hminus⟩ := ShootingTopology.exists_positive_outside_two_open_sets
    (upperExitSet κ α) (lowerExitSet κ α)
    (isOpen_upperExitSet κ α hα) (isOpen_lowerExitSet κ α hα) hupper hlower
    ((disjoint_lower_upperExitSet κ α hκ hα).symm.mono inter_subset_right inter_subset_right)
  exact ⟨G, hG, hminus, hplus⟩

/-- The preceding actual shooting separation in the exact source range
and literal source rate. No global BVP solution is claimed. -/
theorem exists_positive_parameter_outside_exits_sourceRange (κ : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) :
    ∃ G : ℝ, 0 < G ∧
      G ∉ lowerExitSet κ (leftGermRate κ hκ hκ₂) ∧
      G ∉ upperExitSet κ (leftGermRate κ hκ hκ₂) :=
  exists_positive_parameter_outside_exits κ (leftGermRate κ hκ hκ₂) hκ
    (leftGermRate_sq κ hκ hκ₂)

end GiantVortex.CHMOShootingExits

end
