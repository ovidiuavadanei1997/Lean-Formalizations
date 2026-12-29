module

public import GiantVortex.InterfaceJacobiRawDimension
public import GiantVortex.InterfaceJacobiIVP
public import GiantVortex.FiniteLinearIVPBasics

/-! The actual entire raw Cauchy image. Finite-window uniqueness gives
evaluation injectivity. Genuine global continuation reconstructs exactly
the literal public right-data witnesses, including their cutoff jets. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceJacobiCauchyImage

open InterfaceJacobiRawRay InterfaceJacobiRawDimension

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

/-- Actual evaluation at the original cutoff on the whole raw module. -/
@[expose] def evaluation (β : P) (S : ℝ) : rawRay β S →ₗ[ℝ] E where
  toFun Z := Z.val ⟨S, le_rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_apply (β : P) (S : ℝ) (Z : rawRay β S) :
    evaluation β S Z = Z.val ⟨S, le_rfl⟩ := rfl

/-- Same cutoff values force equality on the entire typed ray. The actual
one-sided cutoff derivative is derived, then finite-IVP uniqueness is
consumed separately on every original closed interval [S,t]. -/
theorem evaluation_injective (β : P) (S : ℝ) : Function.Injective (evaluation β S) := by
  intro Z W hZW
  let f : ℝ → E := fun t => Z.val (projIci S t)
  let g : ℝ → E := fun t => W.val (projIci S t)
  have hproj : Continuous (projIci S : ℝ → Ici S) :=
    (continuous_const.max continuous_id).subtype_mk (fun t => le_max_left S t)
  have hf : Continuous f := Z.val.continuous.comp hproj
  have hg : Continuous g := W.val.continuous.comp hproj
  have hfield := InterfaceJacobiMatrix.continuous_field β
  rcases (mem_rawRay_iff β S Z.val).mp Z.property with ⟨hDZ, _, _⟩
  rcases (mem_rawRay_iff β S W.val).mp W.property with ⟨hDW, _, _⟩
  have hdf (t : ℝ) (ht : S < t) :
      HasDerivAt f (InterfaceJacobiMatrix.field β t (f t)) t := by
    simpa only [f, projIci_of_mem (a := S) (x := t) ht.le] using hDZ t ht
  have hdg (t : ℝ) (ht : S < t) :
      HasDerivAt g (InterfaceJacobiMatrix.field β t (g t)) t := by
    simpa only [g, projIci_of_mem (a := S) (x := t) ht.le] using hDW t ht
  have hdfclosed := LinearIVP.hasDerivWithinAt_on_closed_right_ray
    (InterfaceJacobiMatrix.field β) hfield S f hf.continuousOn hdf
  have hdgclosed := LinearIVP.hasDerivWithinAt_on_closed_right_ray
    (InterfaceJacobiMatrix.field β) hfield S g hg.continuousOn hdg
  have hinit : f S = g S := by
    simpa only [f, g, projIci_of_mem (a := S) (x := S) le_rfl,
      evaluation_apply] using hZW
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  have hsub : Icc S (y : ℝ) ⊆ Ici S := fun _ ht => ht.1
  have heq := LinearIVP.finite_path_unique (InterfaceJacobiMatrix.field β) hfield
    S (y : ℝ) S ⟨le_rfl, y.property⟩ f g (hf.continuousOn.mono hsub)
    (fun t ht => (hdfclosed t (hsub ht)).mono hsub) (hg.continuousOn.mono hsub)
    (fun t ht => (hdgclosed t (hsub ht)).mono hsub) hinit
  have h := heq (show (y : ℝ) ∈ Icc S (y : ℝ) from ⟨y.property, le_rfl⟩)
  simpa only [f, g, projIci_of_mem (a := S) (x := (y : ℝ)) y.property] using h

/-- The genuine range submodule of all actual raw cutoff values. -/
@[expose] noncomputable def cauchyRange (β : P) (S : ℝ) : Submodule ℝ E :=
  LinearMap.range (evaluation β S)

theorem mem_cauchyRange_iff (β : P) (S : ℝ) (z : E) :
    z ∈ cauchyRange β S ↔ ∃ Z : rawRay β S, evaluation β S Z = z := Iff.rfl

/-- The range is exactly the literal public right-data set on its whole
carrier. Global classical witnesses and all cutoff jets are produced from
arbitrary raw states by genuine extension; no extension is an input. -/
theorem cauchyRange_eq_interfaceRightData (β : P) (S : ℝ) :
    (cauchyRange β S : Set E) = interfaceRightData β S := by
  ext z
  constructor
  · intro hz
    obtain ⟨Z, hZ⟩ := (mem_cauchyRange_iff β S z).mp hz
    let f : ℝ → E := fun t => Z.val (projIci S t)
    have hf : Continuous f := Z.val.continuous.comp
      ((continuous_const.max continuous_id).subtype_mk (fun t => le_max_left S t))
    rcases (mem_rawRay_iff β S Z.val).mp Z.property with ⟨hD, h0, h1⟩
    have hdf (t : ℝ) (ht : S < t) :
        HasDerivAt f (InterfaceJacobiMatrix.field β t (f t)) t := by
      simpa only [f, projIci_of_mem (a := S) (x := t) ht.le] using hD t ht
    obtain ⟨U, hU, _⟩ := InterfaceJacobiIVP.existsUnique_jacobi_extension_of_right_ray
      β S f hf.continuousOn hdf
    have heq0 : U.1 =ᶠ[atTop] (fun t : ℝ => f t 0) := by
      filter_upwards [eventually_ge_atTop S] with t ht
      exact congrFun (hU.2 t ht) 0
    have heq1 : U.2 =ᶠ[atTop] (fun t : ℝ => f t 1) := by
      filter_upwards [eventually_ge_atTop S] with t ht
      exact congrFun (hU.2 t ht) 1
    have hp : (![U.1 S, U.2 S, deriv U.1 S, deriv U.2 S] : E) = evaluation β S Z := by
      simpa only [f, projIci_of_mem (a := S) (x := S) le_rfl,
        evaluation_apply] using hU.2 S self_mem_Ici
    exact ⟨U, hU.1, (tendsto_congr' heq0).mpr h0, (tendsto_congr' heq1).mpr h1,
      hZ.symm.trans hp.symm⟩
  · rintro ⟨U, hU, h0, h1, hz⟩
    let f : ℝ → E := fun t => ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t]
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
      (InterfaceJacobiMatrix.cauchy_hasDerivAt hU t).continuousAt
    have hm : restrictReal f hf.continuousOn ∈ rawRay β S :=
      (restrictReal_mem_iff f hf.continuousOn).mpr
        ⟨fun t _ => InterfaceJacobiMatrix.cauchy_hasDerivAt hU t, h0, h1⟩
    refine (mem_cauchyRange_iff β S z).mpr ⟨⟨restrictReal f hf.continuousOn, hm⟩, ?_⟩
    exact hz.symm

/-- Evaluation transfers the derived raw dimension to its actual range;
injectivity is the finite-IVP result above, not an assumed dimension fact. -/
theorem cauchyRange_finrank_eq_raw (β : P) (S : ℝ) :
    Module.finrank ℝ (cauchyRange β S) = Module.finrank ℝ (rawRay β S) := by
  exact LinearMap.finrank_range_of_inj (evaluation_injective β S)

/-- Source-only common cutoff for the full literal right-data plane, with
actual range identification and the derived numeral two. -/
theorem exists_uniform_cauchy_plane_dimension (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ YLP : ℝ, 1 ≤ YLP ∧ ∀ β ∈ J, ∀ Y : ℝ, YLP ≤ Y →
      (cauchyRange β Y : Set E) = interfaceRightData β Y ∧
      Module.finrank ℝ (cauchyRange β Y) = 2 := by
  obtain ⟨YLP, hYLP, hd⟩ := exists_uniform_raw_dimension J hJ
  refine ⟨YLP, hYLP, ?_⟩
  intro β hβ Y hY
  exact ⟨cauchyRange_eq_interfaceRightData β Y,
    (cauchyRange_finrank_eq_raw β Y).trans (hd β hβ Y hY).2.2⟩

end GiantVortex.InterfaceJacobiCauchyImage

end
