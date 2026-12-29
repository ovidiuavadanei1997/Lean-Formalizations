module

public import GiantVortex.FiniteWeberFrame
public import GiantVortex.FiniteWeberUniformBounds
public import GiantVortex.RadialFiniteWeberUniformSymbol
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

public section
open Set MeasureTheory
namespace GiantVortex.Internal

theorem finite_weber_frame_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
          let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
          let G : ℝ → ℝ := fun η =>
            (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
            ∃ d g e_d e_g : ℝ → ℝ,
              ContDiffOn ℝ 2 d I ∧ ContDiffOn ℝ 2 g I ∧
              ContDiffOn ℝ 1 e_d I ∧ ContDiffOn ℝ 1 e_g I ∧
              (∀ η ∈ I,
                derivWithin (derivWithin d I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * d η ∧
                derivWithin (derivWithin g I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * g η ∧
                d η * derivWithin g I η - derivWithin d I η * g η = 1 ∧
                0 < d η ∧ 0 < g η ∧
                d η = D η * (1 + e_d η) ∧
                g η = G η * (1 + e_g η) ∧
                |e_d η| + |e_g η| +
                    |derivWithin e_d I η| / p η + |derivWithin e_g I η| / p η +
                    |derivWithin d I η / (p η * D η) + 1| +
                    |derivWithin g I η / (p η * G η) - 1| ≤ C / L ^ 2) ∧
              d T = D T ∧ derivWithin d I T = derivWithin D I T ∧
              derivWithin g I L * G L = g L * derivWithin G I L ∧
              (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F I →
                (∀ η ∈ I, derivWithin (derivWithin F I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * F η) →
                ∃! A : ℝ × ℝ, ∀ η ∈ I, F η = A.1 * d η + A.2 * g η) :=
by
  intro J hJ hJord
  obtain ⟨Lbase, _, C, hC, hsource⟩ := RadialFiniteWeber.exists_uniform_symbol_error_bounds J hJ hJord
  obtain ⟨L₀, hL₀, hbase, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff Lbase C hC.le
  refine ⟨L₀, hL₀, 64 * C, mul_pos (by norm_num) hC, ?_⟩
  intro α L hL
  obtain ⟨N, hN, hs⟩ := hsource α L (hbase.trans hL)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let I := Icc L T
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
  let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
  let G : ℝ → ℝ := fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
  change L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧ _
  obtain ⟨hLT, hTR, hp0, hp, hΦ, hpp, hmass⟩ := hs β hβ n hn U hU hmin
  have hW : ContinuousOn (fun η => (β : ℝ) * Φ η ^ 2) I :=
    continuousOn_const.mul (hΦ.continuousOn.pow 2)
  have hsmallL := hsmall L hL
  have hframe := FiniteWeber.exists_frame p (fun η => (β : ℝ) * Φ η ^ 2)
    hLT hp hp0 hW hsmallL.1 hsmallL.2 hpp hmass
  have hmodelD : FiniteWeber.model p L (-1) 1 = D := funext (fun η => by
    simp only [FiniteWeber.model, FiniteWeber.action, D, S, one_mul, neg_one_mul])
  have hmodelG : FiniteWeber.model p L 1 (1 / 2) = G := funext (fun η => by
    simp only [FiniteWeber.model, FiniteWeber.action, G, S, one_mul])
  rw [hmodelD, hmodelG] at hframe
  obtain ⟨d, g, e_d, e_g, hd, hg, hed, heg, hpoint, hterminal, hterminalp, hrobin, hbasis⟩ := hframe
  refine ⟨hLT, hTR, hp0, d, g, e_d, e_g, hd, hg, hed, heg, ?_, hterminal, hterminalp, hrobin, hbasis⟩
  intro η hη
  obtain ⟨hdeq, hgeq, hWron, hdpos, hgpos, hdvalue, hgvalue, herr⟩ := hpoint η hη
  refine ⟨hdeq, hgeq, hWron, hdpos, hgpos, hdvalue, hgvalue, ?_⟩
  exact herr.trans_eq (mul_div_assoc 64 C (L ^ 2)).symm

end GiantVortex.Internal
end
