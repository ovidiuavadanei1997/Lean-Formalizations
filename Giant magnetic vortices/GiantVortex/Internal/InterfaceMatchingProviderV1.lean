module

public import GiantVortex.Frozen.InterfaceTransferCharacterizationV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

import GiantVortex.Frozen.InterfaceLeftLineV1
import GiantVortex.Frozen.InterfaceRightStableV1
import GiantVortex.InterfaceJacobiEndpointZero
import GiantVortex.InterfaceJacobiIVP
import GiantVortex.InterfaceJacobiBasics
import GiantVortex.InterfaceTransferContinuity
import GiantVortex.CompactLinearLowerBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases

public section

open Filter
open scoped Topology

namespace GiantVortex.Internal

private noncomputable abbrev matchingState (U : (ℝ → ℝ) × (ℝ → ℝ)) (t : ℝ) : Fin 4 → ℝ :=
  ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t]

private def matchingLeftData (β : Set.Ioo (0 : ℝ) 4) (K : ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
    InterfaceJacobiSolution β U ∧
    (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
    Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
    z = matchingState U (-K)}

private theorem matching_kernel_iff
    (β : Set.Ioo (0 : ℝ) 4) (K : ℝ) (ell R₁ R₂ : Fin 4 → ℝ)
    (hell : ell 0 = 1)
    (hleft : matchingLeftData β K = (Submodule.span ℝ {ell} : Set (Fin 4 → ℝ)))
    (hright : interfaceRightData β K =
      (Submodule.span ℝ (Set.range (![R₁, R₂] : Fin 2 → (Fin 4 → ℝ))) : Set (Fin 4 → ℝ)))
    (hind : LinearIndependent ℝ (![R₁, R₂] : Fin 2 → (Fin 4 → ℝ))) :
    (∃ z : Fin 3 → ℝ, z ≠ 0 ∧
      z 0 • interfaceTransfer β K (-K) ell - z 1 • R₁ - z 2 • R₂ = 0) ↔
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceJacobiSolution β U ∧
      (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
        (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
      Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
      Tendsto U.1 atTop (𝓝 0) ∧ Tendsto U.2 atTop (𝓝 0) ∧ U ≠ (0, 0) := by
  constructor
  · rintro ⟨z, hz, hmatch⟩
    have hl : z 0 • ell ∈ matchingLeftData β K := hleft.symm ▸
      (Submodule.mem_span_singleton.mpr ⟨z 0, rfl⟩)
    obtain ⟨U, hU, hUs, hUm, hUd, hUL⟩ := hl
    have hr : z 1 • R₁ + z 2 • R₂ ∈ interfaceRightData β K := by
      simpa only [hright, Matrix.range_cons_cons_empty, SetLike.mem_coe] using
        (Submodule.mem_span_pair.mpr ⟨z 1, z 2, rfl⟩ :
          z 1 • R₁ + z 2 • R₂ ∈ Submodule.span ℝ ({R₁, R₂} : Set (Fin 4 → ℝ)))
    obtain ⟨V, hV, hVr₁, hVr₂, hVR⟩ := hr
    have htransport : z 0 • interfaceTransfer β K (-K) ell = matchingState U K :=
      (map_smul (interfaceTransfer β K (-K)) (z 0) ell).symm.trans
        ((congrArg (interfaceTransfer β K (-K)) hUL).trans
          (InterfaceTransferEvolution.apply_cauchy β K (-K) hU))
    have hstate : matchingState U K = matchingState V K :=
      htransport.symm.trans ((sub_eq_zero.mp ((sub_sub _ _ _).symm.trans hmatch)).trans hVR)
    obtain ⟨W, hW, huniq⟩ := InterfaceJacobiIVP.existsUnique_jacobi_pair β K (matchingState V K)
    have hUV : U = V := (huniq U ⟨hU, hstate⟩).trans (huniq V ⟨hV, rfl⟩).symm
    refine ⟨U, hU, hUs, hUm, hUd, hUV.symm ▸ hVr₁, hUV.symm ▸ hVr₂, ?_⟩
    intro hzero
    have ha : z 0 = 0 := by
      simpa [matchingState, hzero, hell] using congrFun hUL 0
    have hsum : ∑ i : Fin 2, (![z 1, z 2] : Fin 2 → ℝ) i • (![R₁, R₂] : Fin 2 → (Fin 4 → ℝ)) i = 0 := by
      simpa [Fin.sum_univ_two, ha] using
        (sub_eq_zero.mp ((sub_sub _ _ _).symm.trans hmatch)).symm
    have hbc := Fintype.linearIndependent_iff.mp hind (![z 1, z 2] : Fin 2 → ℝ) hsum
    apply hz
    funext i
    fin_cases i <;> first | exact ha | exact hbc 0 | exact hbc 1
  · rintro ⟨U, hU, hUs, hUm, hUd, hUr₁, hUr₂, hUne⟩
    have hl : matchingState U (-K) ∈ matchingLeftData β K :=
      ⟨U, hU, hUs, hUm, hUd, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hleft ▸ hl)
    have hr : matchingState U K ∈ interfaceRightData β K := ⟨U, hU, hUr₁, hUr₂, rfl⟩
    obtain ⟨b, c, hbc⟩ := Submodule.mem_span_pair.mp
      (show matchingState U K ∈ Submodule.span ℝ ({R₁, R₂} : Set (Fin 4 → ℝ)) from by
        simpa only [hright, Matrix.range_cons_cons_empty, SetLike.mem_coe] using hr)
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro hz
      have ha0 : a = 0 := congrFun hz 0
      have hU0 : matchingState U (-K) = matchingState (0, 0) (-K) := by
        simpa [matchingState, ha0] using ha.symm
      obtain ⟨W, hW, huniq⟩ := InterfaceJacobiIVP.existsUnique_jacobi_pair β (-K) (matchingState (0, 0) (-K))
      exact hUne ((huniq U ⟨hU, hU0⟩).trans
        (huniq (0, 0) ⟨InterfaceJacobiBasics.jacobi_zero β, rfl⟩).symm)
    · have ht : a • interfaceTransfer β K (-K) ell = b • R₁ + c • R₂ :=
        (map_smul (interfaceTransfer β K (-K)) a ell).symm.trans
          ((congrArg (interfaceTransfer β K (-K)) ha).trans
            ((InterfaceTransferEvolution.apply_cauchy β K (-K) hU).trans hbc.symm))
      simp [ht]

private theorem euclidean_uniform_lower_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n m : ℕ}
    (T : P → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (hT : Continuous T)
    (hinj : ∀ p, Function.Injective (T p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p z,
      c * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 (T p z) : EuclideanSpace ℝ (Fin m))‖ := by
  let eN := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin n => ℝ)
  let eM := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin m => ℝ)
  let S : P → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun p => eM.symm.toContinuousLinearMap.comp ((T p).comp eN.toContinuousLinearMap)
  have hS : Continuous S := continuous_const.clm_comp (hT.clm_comp continuous_const)
  have hSi : ∀ p, Function.Injective (S p) :=
    fun p => eM.symm.injective.comp ((hinj p).comp eN.injective)
  obtain ⟨c, hc, hbound⟩ := CompactLinearLowerBound.exists_pos_uniform_lower_bound S hS hSi
  exact ⟨c, hc, fun p z => hbound p (WithLp.toLp 2 z)⟩

/-- Proposition 3.9, jointly: endpoint uniqueness, common actual endpoint
families, rank three, a Euclidean lower bound uniform in the parameter for each
fixed cutoff, and rank at every matching point under the exact flow. -/
theorem interface_matching_v1 :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J → Set.OrdConnected J →
      (∀ β : J, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β.val U →
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.val : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) →
        (Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0)) →
        (Tendsto U.1 atTop (𝓝 0) ∧ Tendsto U.2 atTop (𝓝 0)) →
        U = (0, 0)) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ cR : ℝ, 0 < cR ∧ ∃ CR : ℝ, 0 < CR ∧
        ∃ H G : (β : J) →
          {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β.val U},
          let ZH : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(H β).val.1 y, (H β).val.2 y,
              deriv (H β).val.1 y, deriv (H β).val.2 y]
          let ZG : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(G β).val.1 y, (G β).val.2 y,
              deriv (G β).val.1 y, deriv (G β).val.2 y]
          (∀ β : J, ∀ Y : ℝ, K₀ ≤ Y →
            LinearIndependent ℝ (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)) ∧
            interfaceRightData β.val Y =
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ))) :
                  Set (Fin 4 → ℝ))) ∧
          (∀ Y : ℝ, K₀ ≤ Y →
            Continuous (fun β : J => ZH β Y) ∧
            Continuous (fun β : J => ZG β Y)) ∧
          (∀ β : J, ∀ y : ℝ, K₀ ≤ y →
            let a : ℝ := Real.sqrt (2 * (β.val : ℝ))
            let b : ℝ := Real.sqrt 2
            (‖ZH β y - Real.exp (-a * y) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ +
                ‖deriv (ZH β) y +
                  (a * Real.exp (-a * y)) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(a + cR) * y)) ∧
            (‖ZG β y - Real.exp (-b * y) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ +
                ‖deriv (ZG β) y +
                  (b * Real.exp (-b * y)) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(b + cR) * y))) ∧
          ∀ K : ℝ, K₀ ≤ K → ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            (∀ β : J, ell β 0 = 1 ∧ leftData β.val K =
              (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))) ∧
            let M : J → ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun β t =>
              (ContinuousLinearMap.proj (0 : Fin 3)).smulRight
                  (interfaceTransfer β.val t (-K) (ell β)) -
                (ContinuousLinearMap.proj (1 : Fin 3)).smulRight (ZH β t) -
                (ContinuousLinearMap.proj (2 : Fin 3)).smulRight (ZG β t)
            (∀ β : J, Module.finrank ℝ (LinearMap.range (M β K).toLinearMap) = 3) ∧
            (∃ c : ℝ, 0 < c ∧ ∀ (β : J) (z : Fin 3 → ℝ),
              c * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3))‖ ≤
                ‖(WithLp.toLp 2 (M β K z) : EuclideanSpace ℝ (Fin 4))‖) ∧
            ∀ (t : ℝ) (β : J),
              Module.finrank ℝ (LinearMap.range (M β t).toLinearMap) = 3 :=
by
  intro leftData J hJ hJint
  refine ⟨fun β U hU hs hm hr =>
    InterfaceJacobiEndpointZero.eq_zero_of_finite_scalar_trace_and_endpoint_limits
      β.val U hU hs hm hr, ?_⟩
  obtain ⟨YL, hYL, cL, hcL, CL, hCL, hleft⟩ := interface_left_line J hJ
  obtain ⟨YR, cR, hcR, CR, hCR, H, G, hdata, hcont, hasym⟩ := interface_right_stable J hJ hJint
  refine ⟨max YL YR, hYL.trans_le (le_max_left _ _), cR, hcR, CR, hCR, H, G, ?_⟩
  intro ZH ZG
  refine ⟨fun β Y hY => ⟨(hdata β Y ((le_max_right _ _).trans hY)).1,
      (hdata β Y ((le_max_right _ _).trans hY)).2.1⟩,
    fun Y hY => hcont Y ((le_max_right _ _).trans hY),
    fun β y hy => hasym β y ((le_max_right _ _).trans hy), ?_⟩
  intro K hK
  obtain ⟨ell, hell, hellData⟩ := hleft K ((le_max_left _ _).trans hK)
  refine ⟨ell, hell, fun β => ⟨(hellData β).1, (hellData β).2.1⟩, ?_⟩
  intro M
  have hinj : ∀ β : J, Function.Injective (M β K) := by
    intro β
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro z hz
    by_contra hne
    obtain ⟨U, hU, hs, hm, hd, hr₁, hr₂, hUne⟩ :=
      (matching_kernel_iff β.val K (ell β) (ZH β K) (ZG β K)
        (hellData β).1 (hellData β).2.1
        (hdata β K ((le_max_right _ _).trans hK)).2.1
        (hdata β K ((le_max_right _ _).trans hK)).1).mp ⟨z, hne, hz⟩
    exact hUne (InterfaceJacobiEndpointZero.eq_zero_of_finite_scalar_trace_and_endpoint_limits
      β.val U hU hs ⟨hm, hd⟩ ⟨hr₁, hr₂⟩)
  refine ⟨fun β => (LinearMap.finrank_range_of_inj (hinj β)).trans (Module.finrank_fin_fun (R := ℝ)), ?_, ?_⟩
  · let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
    have hclosure : IsCompact (closure J) := by
      simpa only [hJ.isClosed.closure_eq] using hJ
    have hM : Continuous (fun β : J => M β K) := by
      apply continuous_clm_apply.mpr
      intro z
      exact ((InterfaceTransferContinuity.continuous_apply J hclosure K (-K) ell hell).const_smul (z 0)).sub
        (((hcont K ((le_max_right _ _).trans hK)).1).const_smul (z 1)) |>.sub
          (((hcont K ((le_max_right _ _).trans hK)).2).const_smul (z 2))
    exact euclidean_uniform_lower_bound (fun β => M β K) hM hinj
  · intro t β
    have hflow : ∀ z, M β t z = interfaceTransfer β.val t K (M β K z) := by
      intro z
      simp only [M, sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, map_sub, map_smul,
        InterfaceTransferEvolution.apply_trans, ZH, ZG,
        InterfaceTransferEvolution.apply_cauchy β.val t K (H β).property,
        InterfaceTransferEvolution.apply_cauchy β.val t K (G β).property]
    have hti : Function.Injective (M β t) := fun z w hzw =>
      hinj β ((interfaceTransfer β.val t K).injective
        ((hflow z).symm.trans (hzw.trans (hflow w))))
    exact (LinearMap.finrank_range_of_inj hti).trans (Module.finrank_fin_fun (R := ℝ))

end GiantVortex.Internal

end
