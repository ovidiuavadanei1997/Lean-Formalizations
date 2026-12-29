module

public import GiantVortex.InterfaceGlobalNormalizedModes
public import GiantVortex.InterfaceCoarseRawContinuity
public import GiantVortex.InterfaceRightStableJointRaw

/-! Source-only joint assembly for one genuine global normalized family.
The stronger outputs retain complete raw classification and actual later
construction identity; the later frame uses the initial-only coarse route. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceRightStableJointAssembly

open InterfaceJacobiRawRay InterfaceJacobiCauchyImage InterfaceJacobiRightFrame
open InterfaceJostGlobalExtension InterfaceJostGlobalModeFacts InterfaceSpectralRates
open InterfaceJacobiChannelClassification InterfaceJacobiRawChannelCoefficients
open InterfaceRightStableJointRaw

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Pair" => (ℝ → ℝ) × (ℝ → ℝ)

/-- All analytic inputs and cutoffs are produced from compact closure.
One U precedes every later cutoff and observation. Whole raw competitors
retain their original carriers and their unrestricted coefficient uniqueness. -/
theorem exists_joint_right_stable_family (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ S c C : ℝ, 1 ≤ S ∧ 0 < c ∧ 0 < C ∧
      ∃ U : (j : Fin 2) → (β : J) → {V : Pair // InterfaceJacobiSolution (β : P) V},
        (∀ (β : J) (j i : Fin 2),
          Tendsto (fun y => Real.exp (mass (β : P) i*y) *
            (![ (U j β).val.1 y,(U j β).val.2 y] : Fin 2 → ℝ) i)
            atTop (𝓝 (if i=j then (1 : ℝ) else 0))) ∧
        (∀ (β : J) (j : Fin 2), Tendsto (U j β).val.1 atTop (𝓝 0) ∧
          Tendsto (U j β).val.2 atTop (𝓝 0)) ∧
        (∀ (β : J) (Y : ℝ),
          LinearIndependent ℝ (fun j : Fin 2 => cauchyState (β : P) (U j β) Y)) ∧
        (∀ (β : J) (j : Fin 2) (Y : ℝ),
          cauchyState (β : P) (U j β) Y ∈ interfaceRightData (β : P) Y) ∧
        (∀ (β : J) (Y : ℝ), S ≤ Y →
          interfaceRightData (β : P) Y =
            (Submodule.span ℝ (range (fun j : Fin 2 => cauchyState (β : P) (U j β) Y)) : Set E) ∧
          Module.finrank ℝ
            (Submodule.span ℝ (range (fun j : Fin 2 => cauchyState (β : P) (U j β) Y))) = 2) ∧
        (∀ j : Fin 2,
          Continuous (fun p : J × Ici S => cauchyState (p.1 : P) (U j p.1) (p.2 : ℝ))) ∧
        (∀ (Y : ℝ), S ≤ Y → ∀ j : Fin 2,
          Continuous (fun β : J => cauchyState (β : P) (U j β) Y)) ∧
        (∀ (β : J) (j : Fin 2) (y : ℝ), S ≤ y →
          ‖cauchyState (β : P) (U j β) y -
              Real.exp (-mass (β : P) j*y) • leadingState (β : P) j‖ +
            ‖deriv (cauchyState (β : P) (U j β)) y +
              (mass (β : P) j*Real.exp (-mass (β : P) j*y)) • leadingState (β : P) j‖ ≤
                C*Real.exp (-(mass (β : P) j+c)*y)) ∧
        (∀ (β : J) (W : {V : Pair // InterfaceJacobiSolution (β : P) V}),
          Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0) →
          ∃ a : Fin 2 → ℝ,
            (∀ y : ℝ, cauchyState (β : P) W y =
              ∑ j : Fin 2, a j • cauchyState (β : P) (U j β) y) ∧
            (∀ i : Fin 2, Tendsto (fun y => Real.exp (mass (β : P) i*y) *
              (![W.val.1 y,W.val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 (a i))) ∧
            (∀ b : Fin 2 → ℝ,
              (∀ y : ℝ, cauchyState (β : P) W y =
                ∑ j : Fin 2, b j • cauchyState (β : P) (U j β) y) → b=a)) ∧
        (∀ (β : J) (W : {V : Pair // InterfaceJacobiSolution (β : P) V}),
          Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0) →
          (∀ i : Fin 2, Tendsto (fun y => Real.exp (mass (β : P) i*y) *
            (![W.val.1 y,W.val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 0)) → W.val=(0,0)) ∧
        (∀ (β : J) (W : {V : Pair // InterfaceJacobiSolution (β : P) V}),
          Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0) →
          ∀ j : Fin 2,
            (∀ i : Fin 2, Tendsto (fun y => Real.exp (mass (β : P) i*y) *
              (![W.val.1 y,W.val.2 y] : Fin 2 → ℝ) i)
              atTop (𝓝 (if i=j then (1 : ℝ) else 0))) → W=U j β) ∧
        (∀ (β : J) (Sraw : ℝ),
          LinearIndependent ℝ (fun j : Fin 2 => stateRestriction (β : P) Sraw (U j β)) ∧
          Submodule.span ℝ (range (fun j : Fin 2 => stateRestriction (β : P) Sraw (U j β))) =
            rawRay (β : P) Sraw) ∧
        (∀ (β : J) (Sraw : ℝ) (Z : rawRay (β : P) Sraw),
          ∃ a : Fin 2 → ℝ,
            (∀ y : Ici Sraw, Z.val y =
              ∑ j : Fin 2, a j • cauchyState (β : P) (U j β) (y : ℝ)) ∧
            (∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass (β : P) i*t) *
              (![Z.val (projIci Sraw t) 0,Z.val (projIci Sraw t) 1] : Fin 2 → ℝ) i)
              atTop (𝓝 (a i))) ∧
            (∀ b : Fin 2 → ℝ,
              (∀ y : Ici Sraw, Z.val y =
                ∑ j : Fin 2, b j • cauchyState (β : P) (U j β) (y : ℝ)) → b=a)) ∧
        (∀ (β : J) (Sraw : ℝ) (Z : rawRay (β : P) Sraw),
          (∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass (β : P) i*t) *
            (![Z.val (projIci Sraw t) 0,Z.val (projIci Sraw t) 1] : Fin 2 → ℝ) i)
            atTop (𝓝 0)) → Z=0) ∧
        (∀ (β : J) (Sraw : ℝ) (Z : rawRay (β : P) Sraw) (j : Fin 2),
          (∀ i : Fin 2, Tendsto (fun t : ℝ => Real.exp (mass (β : P) i*t) *
            (![Z.val (projIci Sraw t) 0,Z.val (projIci Sraw t) 1] : Fin 2 → ℝ) i)
            atTop (𝓝 (if i=j then (1 : ℝ) else 0))) →
          ∃ W : {V : Pair // InterfaceJacobiSolution (β : P) V},
            W=U j β ∧ ∀ y : Ici Sraw, cauchyState (β : P) W (y : ℝ)=Z.val y) ∧
        (∀ T : ℝ, S ≤ T →
          ∃ V : (j : Fin 2) → (β : J) → {W : Pair // InterfaceJacobiSolution (β : P) W},
            (∀ (β : J) (j : Fin 2), V j β=U j β) ∧
            (∀ Y : ℝ, T ≤ Y → ∀ j : Fin 2,
              Continuous (fun β : J => cauchyState (β : P) (V j β) Y)) ∧
            (∀ (β : J) (j : Fin 2) (y : ℝ), T ≤ y →
              ‖cauchyState (β : P) (V j β) y -
                  Real.exp (-mass (β : P) j*y) • leadingState (β : P) j‖ +
                ‖deriv (cauchyState (β : P) (V j β)) y +
                  (mass (β : P) j*Real.exp (-mass (β : P) j*y)) • leadingState (β : P) j‖ ≤
                    C*Real.exp (-(mass (β : P) j+c)*y)) ∧
            (∀ (β : J) (j i : Fin 2),
              Tendsto (fun y => Real.exp (mass (β : P) i*y) *
                (![ (V j β).val.1 y,(V j β).val.2 y] : Fin 2 → ℝ) i)
                atTop (𝓝 (if i=j then (1 : ℝ) else 0))) ∧
            (∀ (β : J) (j : Fin 2), Tendsto (V j β).val.1 atTop (𝓝 0) ∧
              Tendsto (V j β).val.2 atTop (𝓝 0)) ∧
            (∀ (β : J) (Y : ℝ), T ≤ Y →
              LinearIndependent ℝ (fun j : Fin 2 => cauchyState (β : P) (V j β) Y)) ∧
            (∀ (β : J) (j : Fin 2) (Y : ℝ),
              cauchyState (β : P) (V j β) Y ∈ interfaceRightData (β : P) Y)) := by
  obtain ⟨Ydim, _hYdim, hDimension⟩ := exists_uniform_cauchy_plane_dimension J hJ
  obtain ⟨Ymode, c, C, _hYmode, hc, hC, hMain⟩ :=
    InterfaceGlobalNormalizedModes.exists_global_normalized_modes J hJ
  obtain ⟨Ycont, _hYcont, hCoarse⟩ :=
    InterfaceCoarseRawContinuity.exists_uniform_raw_family_continuity_of_initial_value J hJ
  let S : ℝ := max 1 (max Ymode (max Ydim Ycont))
  have hOne : 1 ≤ S := le_max_left _ _
  have hMode : Ymode ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hDim : Ydim ≤ S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCont : Ycont ≤ S :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨U, hInitial, hError, hChannels, hRaw, _hMainLI, hMembership⟩ := hMain S hMode
  have hd (β : J) : Module.finrank ℝ (cauchyRange (β : P) S) = 2 :=
    (hDimension (β : P) β.property S hDim).2
  have hLI (β : J) (Y : ℝ) :
      LinearIndependent ℝ (fun j : Fin 2 => cauchyState (β : P) (U j β) Y) :=
    linearIndependent_of_channel_limits (β : P) (fun j => U j β) (hChannels β) Y
  have hSpan (β : J) (Y : ℝ) (hY : S ≤ Y) :=
    span_eq_rightData_of_finrank (β : P) Y
      (fun j : Fin 2 => cauchyState (β : P) (U j β) Y)
      (fun j => hMembership β j Y) (hLI β Y)
      (hDimension (β : P) β.property Y (hDim.trans hY)).2
  let W : (j : Fin 2) → (β : J) → rawRay (β : P) S := fun j β =>
    ⟨stateRestriction (β : P) S (U j β), stateRestriction_mem (β : P) S (U j β) (hRaw β j)⟩
  have hJoint (j : Fin 2) :
      Continuous (fun p : J × Ici S => cauchyState (p.1 : P) (U j p.1) (p.2 : ℝ)) := by
    have hAtS : Continuous (fun β : J => (W j β).val ⟨S, le_rfl⟩) :=
      hInitial S le_rfl j
    exact hCoarse S hCont (W j) hAtS
  have hFixed (Y : ℝ) (hY : S ≤ Y) (j : Fin 2) :
      Continuous (fun β : J => cauchyState (β : P) (U j β) Y) :=
    (hJoint j).comp (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : J => (⟨Y, hY⟩ : Ici S))))
  refine ⟨S, c, C, hOne, hc, hC, U, hChannels, hRaw, hLI, hMembership,
    (fun β Y hY => ⟨(hSpan β Y hY).1.symm, (hSpan β Y hY).2⟩),
    hJoint, hFixed, hError, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β V hV
    exact exists_global_raw_coefficients_and_limits (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) V hV
  · intro β V hV hZero
    exact eq_zero_of_zero_channels (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) V hV hZero
  · intro β V hV j hDelta
    exact eq_mode_of_channel_limits (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) V hV j hDelta
  · intro β Sraw
    exact raw_ray_function_frame (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) Sraw
  · intro β Sraw Z
    exact exists_raw_ray_coefficients_and_limits (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) Sraw Z
  · intro β Sraw Z hZero
    exact raw_ray_eq_zero_of_zero_channels (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) Sraw Z hZero
  · intro β Sraw Z j hDelta
    exact exists_global_extension_eq_mode_of_raw_ray_channels (β : P) S
      (fun j => U j β) (hRaw β) (hChannels β) (hd β) Sraw Z j hDelta
  · intro T hT
    obtain ⟨V, hVC0, hVError, hVChannels, hVRaw, hVLI, hVMembership⟩ :=
      hMain T (hMode.trans hT)
    have hVU (β : J) (j : Fin 2) : V j β = U j β :=
      normalized_families_eq (β : P) S (fun j => U j β) (fun j => V j β)
        (hRaw β) (hChannels β) (hd β) (hVRaw β) (hVChannels β) j
    exact ⟨V, hVU, hVC0, hVError, hVChannels, hVRaw, hVLI, hVMembership⟩

end GiantVortex.InterfaceRightStableJointAssembly

end
