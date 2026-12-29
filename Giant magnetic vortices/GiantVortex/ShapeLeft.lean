module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GiantVortex.Frozen.LeftProjectionV1
import GiantVortex.ShapeFiniteOverlap
import GiantVortex.ShapeExponent
import GiantVortex.ShapeRadius
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Linarith

public section
open Set Filter
namespace GiantVortex.Shape

/-- Take the degree limit at fixed matching distance before sending that
distance to infinity. Uniqueness of the normalized tail limit fixes the
same amplitude in the two conclusions. -/
theorem normal_side (β : Ioo (0 : ℝ) 4) :
    (∃ Cβ : ℝ, 0 < Cβ ∧
      (∀ α : Ioo (0 : ℝ) (1 / 3), ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
            ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
              |U.1 (R + y) / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
                Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ ε) ∧
      (∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ y : ℝ, L ≤ -y →
        |(interfaceOrbit β).1 y / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ C / |y| ^ 2)) := by
  let J : Set (Ioo (0 : ℝ) 4) := {β}
  let t : J := ⟨β, rfl⟩
  obtain ⟨B, hB, hlim, Lf, C, hC, hfinite⟩ :=
    finite_overlap J isCompact_singleton ordConnected_singleton
  refine ⟨B t, hB t, ?_, ?_⟩
  · intro α ε hε
    obtain ⟨_, _, D, _, _, hD, Ns, hNs, hs⟩ := radius_and_slope β
    obtain ⟨δ, hδ, hratio⟩ := eventually_weber_ratio β.property.1 α.property.2 hD (hB t) hε
    obtain ⟨Nr, _, hr⟩ :=
      RadialFiniteWeber.canonical_radius_eventually J isCompact_singleton hratio
    refine ⟨max 1 (max Lf (C / (δ / 2))), le_max_left _ _, ?_⟩
    intro L hL
    have h1 := (le_max_left _ _).trans hL
    have hbase := (le_max_right _ _).trans hL
    have hsmall : C / L ^ 2 ≤ δ / 2 := by
      have hsq : L ≤ L ^ 2 := by nlinarith only [h1]
      apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le h1))).mpr
      rw [mul_comm]
      exact (div_le_iff₀ (half_pos hδ)).mp (((le_max_right _ _).trans hbase).trans hsq)
    obtain ⟨Nf, _, hf⟩ := hfinite L ((le_max_left _ _).trans hbase) α (δ / 2) (half_pos hδ)
    refine ⟨max Ns (max Nf Nr), hNs.trans (le_max_left _ _), ?_⟩
    intro n hn U hU hm R
    have hn' := (le_max_right _ _).trans hn
    obtain ⟨hLM, hMR, hv⟩ := hf t n ((le_max_left _ _).trans hn') U hU hm
    refine ⟨hLM, hMR, ?_⟩
    intro y hy hy'
    obtain ⟨A, r, hA, her, he⟩ := hv y hy hy'
    have hchange := hr β rfl n ((le_max_right _ _).trans hn') U hU hm
    have hslope := (hs n ((le_max_left _ _).trans hn) U hU hm).2.2
    change U.1 (R + y) = _ at he
    rw [he]
    exact hchange _ y A r hslope (h1.trans hy) hy'
      (hA.trans (by linarith only [hsmall])) (her.trans (hsmall.trans (half_le_self hδ.le)))
  · obtain ⟨B', _, _, hlim', L, _, K, hK, htail, _⟩ :=
      left_weber_projection J isCompact_singleton ordConnected_singleton
    have hid : B t = B' t := tendsto_nhds_unique (hlim t) (hlim' t)
    refine ⟨K, max 1 L, hK, le_max_left _ _, ?_⟩
    intro y hy
    have hy0 : y ≤ 0 := by linarith only [(le_max_left _ _).trans hy]
    rw [hid, abs_of_nonpos hy0]
    simpa only [neg_neg, neg_sq] using (htail t (-y) ((le_max_right _ _).trans hy)).1

end GiantVortex.Shape
end
