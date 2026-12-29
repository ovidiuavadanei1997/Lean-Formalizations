module

public import GiantVortex.LeftlineActualPhiTracePreludeV1
public import GiantVortex.LeftlineInterfacePhysicalStateFamilyV1
public import GiantVortex.LeftlineRecessiveStateClassificationV1
public import GiantVortex.LeftlineScalarVelocityZeroLimitV1
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual interface amplitude identification from the same scalar equation
and genuine state traces. The final caller constructs the physical family
over closure J and restricts that SAME family only after obtaining compact
positive amplitude bounds. No Phi/model quotient limit is an input. -/

public section

open Set Real Filter
open scoped Topology

namespace GiantVortex.LeftlineActualPhiAmplitudeV1

open WeberActualModelKernel

/-- An actual normalized positive solution of the j=1 scalar equation is
proportional to the actual Phi, including the actual velocity identity.
Only D has a model-ratio normalization; every required state trace is proved. -/
theorem actual_amplitude_of_normalized_scalar_state
    (β : Ioo (0 : ℝ) 4) (R : ℝ) (D E : C(Iic (-R), ℝ))
    (hpos : ∀ y : Iic (-R), 0 < D y)
    (hjets : ∀ y : Iic (-R),
      HasDerivWithinAt (clamp D) (E y) (Iic (-R)) y.val ∧
      HasDerivWithinAt (clamp E)
        (((interfaceOrbit β).2 y.val ^ 2 + (β : ℝ) * ((interfaceOrbit β).1 y.val ^ 2 - 1)) * D y)
        (Iic (-R)) y.val)
    (hnormal : Tendsto (fun y : Iic (-R) => D y /
      (|y.val| ^ ((Real.sqrt (β : ℝ) - 1) / 2) * Real.exp (-Real.sqrt (β : ℝ) * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-R) => y.val) atBot) (𝓝 (1 : ℝ))) :
    let Amp := (interfaceOrbit β).1 (-R) / D ⟨-R, le_rfl⟩
    0 < Amp ∧ ∀ y : Iic (-R),
      (interfaceOrbit β).1 y.val = Amp * D y ∧
      deriv (interfaceOrbit β).1 y.val = Amp * E y := by
  let M := fun y : ℝ => |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
    Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)
  let p := fun y : ℝ => (interfaceOrbit β).2 y ^ 2 +
    (β : ℝ) * ((interfaceOrbit β).1 y ^ 2 - 1)
  let r : ℝ → Iic (-R) := fun y => ⟨min y (-R), mem_Iic.mpr (min_le_right y (-R))⟩
  have hr : Tendsto r atBot (comap (fun y : Iic (-R) => y.val) atBot) := by
    apply tendsto_comap_iff.mpr
    apply (tendsto_id : Tendsto (fun y : ℝ => y) atBot atBot).congr'
    filter_upwards [eventually_le_atBot (-R)] with y hy
    exact (min_eq_left hy).symm
  have hratio : Tendsto (fun y : ℝ => clamp D y / M y) atBot (𝓝 (1 : ℝ)) := by
    apply (hnormal.comp hr).congr'
    filter_upwards [eventually_le_atBot (-R)] with y hy
    have hry : r y = ⟨y, mem_Iic.mpr hy⟩ := Subtype.ext (min_eq_left hy)
    change D (r y) / M (r y).val = clamp D y / M y
    rw [hry, clamp_apply D hy]
  have hm := actual_scalar_potential_gaussian_traces β ((Real.sqrt (β : ℝ) - 1) / 2)
  have hMpos (y : ℝ) (hy : y < 0) : 0 < M y :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne) _) (Real.exp_pos _)
  have hDzero : Tendsto (clamp D) atBot (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ => (clamp D y / M y) * M y) atBot (𝓝 0) := by
      simpa only [mul_zero] using hratio.mul hm.1
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    exact div_mul_cancel₀ _ (hMpos y hy).ne'
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hp : Continuous p :=
    (hU.2.1.continuous.pow 2).add
      (continuous_const.mul ((hU.1.continuous.pow 2).sub continuous_const))
  let F : C(Iic (-R), ℝ) :=
    ⟨fun y => p y.val * D y, (hp.comp continuous_subtype_val).mul D.continuous⟩
  have hFzero : Tendsto (clamp F) atBot (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ => (p y * M y) * (clamp D y / M y)) atBot (𝓝 0) := by
      simpa only [zero_mul] using hm.2.mul hratio
    apply ht.congr'
    filter_upwards [eventually_le_atBot (-R), eventually_lt_atBot (0 : ℝ)] with y hyR hy0
    rw [clamp_apply D hyR, clamp_apply F hyR]
    change (p y * M y) * (D ⟨y, mem_Iic.mpr hyR⟩ / M y) =
      p y * D ⟨y, mem_Iic.mpr hyR⟩
    field_simp [(hMpos y hy0).ne']
  have hEzero := LeftlineScalarVelocityZeroLimitV1.velocity_tendsto_zero_of_position_and_forcing
    D E F (fun y => (hjets y).1) (fun y => (hjets y).2) hDzero hFzero
  have hu : ∀ y ∈ Iic (-R),
      HasDerivWithinAt (interfaceOrbit β).1 (deriv (interfaceOrbit β).1 y) (Iic (-R)) y :=
    fun y _ => (hU.1.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt
  have hup : ∀ y ∈ Iic (-R),
      HasDerivWithinAt (deriv (interfaceOrbit β).1) (p y * (interfaceOrbit β).1 y) (Iic (-R)) y := by
    intro y _hy
    have hd := (hU.1.differentiable_deriv_two y).hasDerivAt.hasDerivWithinAt (s := Iic (-R))
    apply hd.congr_deriv
    rw [hU.2.2.1 y]
    dsimp only [p]
    ring
  have hv : ∀ y ∈ Iic (-R), HasDerivWithinAt (clamp D) (clamp E y) (Iic (-R)) y := by
    intro y hy
    rw [clamp_apply E hy]
    exact (hjets ⟨y, hy⟩).1
  have hvp : ∀ y ∈ Iic (-R), HasDerivWithinAt (clamp E) (p y * clamp D y) (Iic (-R)) y := by
    intro y hy
    rw [clamp_apply D hy]
    exact (hjets ⟨y, hy⟩).2
  have hclass := LeftlineRecessiveStateClassificationV1.existsUnique_amplitude_of_zero_state_traces
    p (interfaceOrbit β).1 (deriv (interfaceOrbit β).1) (clamp D) (clamp E)
    hu hup hv hvp
    (fun y hy => by rw [clamp_apply D hy]; exact hpos ⟨y, hy⟩)
    hU.2.2.2.2.1 (actual_scalar_velocity_tendsto_zero β) hDzero hEzero
  have hcpos := ((interfaceOrbit_characterization β).2.1 (-R)).1
  refine ⟨?_, ?_⟩
  · simpa only [clamp_apply D (le_refl (-R))] using hclass.2.2 hcpos
  · intro y
    simpa only [clamp_apply D (le_refl (-R)), clamp_apply D y.property,
      clamp_apply E y.property] using hclass.1 y.val y.property

/-- Only the actual source parameter hypotheses produce one shared j-family,
its full physical jets/normalization/comparisons, and the actual continuous
positive Phi amplitude with common bounds. Compactness is used on closure J
before restricting this same family to J; empty/disconnected J are allowed. -/
theorem exists_common_physical_family_with_actual_phi_amplitude
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∃ D E : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ),
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-R) => D p.1 p.2) ∧
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-R) => E p.1 p.2) ∧
        (∀ a : J × Icc (1 : ℝ) 3,
          (∀ y : Iic (-R),
            HasDerivWithinAt (clamp (D a)) (E a y) (Iic (-R)) (y : ℝ) ∧
            HasDerivWithinAt (clamp (E a))
              (((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2 y ^ 2 +
                (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
                  ((a.2 : ℝ) * (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1 y ^ 2 - 1)) *
                D a y) (Iic (-R)) (y : ℝ)) ∧
          Tendsto (fun y : Iic (-R) => D a y /
            (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
              Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2)))
            (comap (fun y : Iic (-R) => (y : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ y : Iic (-R), 0 < D a y ∧
            (10 / 21 : ℝ) *
              (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
                Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2)) ≤ D a y ∧
            D a y ≤ (12 / 7 : ℝ) *
              (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
                Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2)))) ∧
        ∃ Amp : J → ℝ, Continuous Amp ∧ ∃ Alo Ahi : ℝ, 0 < Alo ∧ 0 < Ahi ∧
          ∀ β : J, 0 < Amp β ∧ Alo ≤ Amp β ∧ Amp β ≤ Ahi ∧
            Amp β = (interfaceOrbit β.val).1 (-R) /
              D (β, ⟨1, by constructor <;> norm_num⟩) ⟨-R, le_rfl⟩ ∧
            ∀ y : Iic (-R),
              (interfaceOrbit β.val).1 y.val = Amp β * D (β, ⟨1, by constructor <;> norm_num⟩) y ∧
              deriv (interfaceOrbit β.val).1 y.val = Amp β * E (β, ⟨1, by constructor <;> norm_num⟩) y := by
  let K : Set (Ioo (0 : ℝ) 4) := closure J
  have hK : IsCompact (closure K) := by simpa only [K, closure_closure] using hJ
  have hKcompact : IsCompact K := hJ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  obtain ⟨R, hR, DK, EK, hDK, hEK, hstateK⟩ :=
    InterfacePhysicalStateFamily.exists_common_interface_physical_state_family K hK
  let jone : Icc (1 : ℝ) 3 := ⟨1, by constructor <;> norm_num⟩
  let y0 : Iic (-R) := ⟨-R, le_rfl⟩
  let u0 : K → ℝ := fun β => (interfaceOrbit β.val).1 (-R)
  let v0 : K → ℝ := fun β => DK (β, jone) y0
  have hu0 : Continuous u0 :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous K hK).comp
      (continuous_id.prodMk continuous_const)
  have hv0 : Continuous v0 := hDK.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hu0pos (β : K) : 0 < u0 β := ((interfaceOrbit_characterization β.val).2.1 (-R)).1
  have hv0pos (β : K) : 0 < v0 β := ((hstateK (β, jone)).2.2 y0).1
  have hAmpCont : Continuous (fun β : K => u0 β / v0 β) :=
    hu0.div hv0 (fun β => (hv0pos β).ne')
  have hAmpBounds := LeftlineRecessiveStateClassificationV1.continuous_ratio_compact_positive_bounds
    (isCompact_univ : IsCompact (univ : Set K)) u0 v0 hu0.continuousOn hv0.continuousOn
    (fun β _ => hu0pos β) (fun β _ => hv0pos β)
  obtain ⟨Alo, Ahi, hAlo, hAhi, hBounds⟩ := hAmpBounds.2
  have hIdentity (β : K) : ∀ y : Iic (-R),
      (interfaceOrbit β.val).1 y.val = (u0 β / v0 β) * DK (β, jone) y ∧
      deriv (interfaceOrbit β.val).1 y.val = (u0 β / v0 β) * EK (β, jone) y := by
    have hc := actual_amplitude_of_normalized_scalar_state β.val R (DK (β, jone)) (EK (β, jone))
      (fun y => ((hstateK (β, jone)).2.2 y).1)
      (by intro y; simpa only [jone, one_mul] using (hstateK (β, jone)).1 y)
      (by simpa only [Real.rpow_eq_pow] using (hstateK (β, jone)).2.1)
    exact hc.2
  let ι : J → K := fun β => ⟨β.val, subset_closure β.property⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let f : (J × Icc (1 : ℝ) 3) → (K × Icc (1 : ℝ) 3) := fun a => (ι a.1, a.2)
  have hf : Continuous f := (hι.comp continuous_fst).prodMk continuous_snd
  let D : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ) := fun a => DK (f a)
  let E : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ) := fun a => EK (f a)
  let Amp : J → ℝ := fun β => u0 (ι β) / v0 (ι β)
  refine ⟨R, hR, D, E,
    hDK.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    hEK.comp ((hf.comp continuous_fst).prodMk continuous_snd), ?_,
    Amp, hAmpCont.comp hι, Alo, Ahi, hAlo, hAhi, ?_⟩
  · intro a
    exact hstateK (f a)
  · intro β
    have hb := hBounds (ι β) (mem_univ _)
    refine ⟨div_pos (hu0pos _) (hv0pos _), hb.1, hb.2, rfl, ?_⟩
    intro y
    exact hIdentity (ι β) y

end GiantVortex.LeftlineActualPhiAmplitudeV1

end
