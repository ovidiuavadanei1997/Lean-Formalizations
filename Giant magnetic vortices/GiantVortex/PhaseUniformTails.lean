module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.PhaseOrders
public import GiantVortex.MidpointJets
import GiantVortex.InterfaceHalfheight
public import GiantVortex.WeightedParameterCriterion
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Lemma 3.4 from the compactness of the midpoint normalization, the
intercept formula and a continuous shift. The last weighted truncation is
shared with the original proof. -/
public section

open Set Filter
open scoped Topology

namespace GiantVortex.Midpoint

theorem interface_uniform_tails :
    ∃ N : ℕ → ℕ,
      ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact (closure J) →
        ∃ c : ℝ, 0 < c ∧
          (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
            ∀ β ∈ J,
              (∀ y : ℝ, y ≤ -1 →
                |iteratedDeriv k (interfaceOrbit β).1 y| +
                    |iteratedDeriv k
                      (fun t : ℝ => (interfaceOrbit β).2 t +
                        Real.sqrt (β : ℝ) * t) y| ≤
                  C * Real.sqrt (1 + y ^ 2) ^ (N k) * Real.exp (-c * y ^ 2)) ∧
              (∀ y : ℝ, 1 ≤ y →
                |iteratedDeriv k (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y| +
                    |iteratedDeriv k (interfaceOrbit β).2 y| ≤
                  C * Real.exp (-c * y))) ∧
          (∀ k : ℕ, ∀ c' : ℝ, 0 < c' → c' < c →
            ∀ β ∈ J, ∀ ε : ℝ, 0 < ε →
              ∃ δ : ℝ, 0 < δ ∧
                ∀ β' ∈ J, |(β' : ℝ) - (β : ℝ)| < δ →
                  (∀ j : ℕ, j ≤ k → ∀ y : ℝ, y ≤ 0 →
                    Real.exp (c' * y ^ 2) *
                      (|iteratedDeriv j (interfaceOrbit β').1 y -
                          iteratedDeriv j (interfaceOrbit β).1 y| +
                        |iteratedDeriv j
                            (fun t : ℝ => (interfaceOrbit β').2 t +
                              Real.sqrt (β' : ℝ) * t) y -
                          iteratedDeriv j
                            (fun t : ℝ => (interfaceOrbit β).2 t +
                              Real.sqrt (β : ℝ) * t) y|) < ε) ∧
                  (∀ j : ℕ, j ≤ k → ∀ y : ℝ, 0 ≤ y →
                    Real.exp (c' * y) *
                      (|iteratedDeriv j
                            (fun t : ℝ => 1 - (interfaceOrbit β').1 t) y -
                          iteratedDeriv j
                            (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y| +
                        |iteratedDeriv j (interfaceOrbit β').2 y -
                          iteratedDeriv j (interfaceOrbit β).2 y|) < ε)) := by
  refine ⟨(fun _ : ℕ => 0), ?_⟩
  intro J hJ
  obtain ⟨b, _, hb, _, _, hLower⟩ :=
    InterfaceParameterWindow.exists_common_bounds J hJ
  have hcanonical (τ : Ioo (0 : ℝ) 4) : InterfaceSolution τ (interfaceOrbit τ) :=
    ((interfaceOrbit_characterization τ).1 _).mpr rfl
  let I := {τ : Ioo (0 : ℝ) 4 // τ ∈ closure J}
  choose m hm using (fun τ => (InterfaceHalfheight.exists_unique_halfheight (hcanonical τ)).exists)
  obtain ⟨hmK, c, hc, hEst⟩ := transferred_orders m hm (closure J) hJ hb hLower
  refine ⟨c, hc, ?_, ?_⟩
  · intro k
    obtain ⟨C, hC, hAll⟩ := hEst k
    refine ⟨C, hC, ?_⟩
    intro β hβ
    have hh := hAll (show I from ⟨β, subset_closure hβ⟩)
    constructor
    · intro y hy
      simpa only [pow_zero, mul_one] using hh.1 y hy
    · exact hh.2
  · intro k c' hc' hcc' β hβ ε hε
    let P : Ioo (0 : ℝ) 4 → ℕ → ℝ → (Fin 4 → ℝ) := fun τ j y =>
      ![iteratedDeriv j (interfaceOrbit τ).1 y,
        iteratedDeriv j (fun t => (interfaceOrbit τ).2 t + Real.sqrt (τ : ℝ) * t) y,
        iteratedDeriv j (fun t => 1 - (interfaceOrbit τ).1 t) y,
        iteratedDeriv j (interfaceOrbit τ).2 y]
    have hB : ∀ j : ℕ, j ≤ k → ∃ Cj : ℝ, 0 < Cj ∧
        (∀ τ ∈ J, ∀ y : ℝ, y ≤ -1 →
          |P τ j y 0| + |P τ j y 1| ≤ Cj * Real.exp (-c * y ^ 2)) ∧
        (∀ τ ∈ J, ∀ y : ℝ, 1 ≤ y →
          |P τ j y 2| + |P τ j y 3| ≤ Cj * Real.exp (-c * y)) := by
      intro j _hj
      obtain ⟨Cj, hCj, hAll⟩ := hEst j
      refine ⟨Cj, hCj, ?_, ?_⟩
      · intro τ hτ y hy
        change |iteratedDeriv j (interfaceOrbit τ).1 y| +
          |iteratedDeriv j (fun t => (interfaceOrbit τ).2 t + Real.sqrt (τ : ℝ) * t) y| ≤
            Cj * Real.exp (-c * y ^ 2)
        exact (hAll (show I from ⟨τ, subset_closure hτ⟩)).1 y hy
      · intro τ hτ y hy
        change |iteratedDeriv j (fun t => 1 - (interfaceOrbit τ).1 t) y| +
          |iteratedDeriv j (interfaceOrbit τ).2 y| ≤ Cj * Real.exp (-c * y)
        exact (hAll (show I from ⟨τ, subset_closure hτ⟩)).2 y hy
    have hLseq : ∀ u : ℕ → Ioo (0 : ℝ) 4, (∀ n : ℕ, u n ∈ J) →
        Tendsto u atTop (𝓝 β) → ∀ j : ℕ, j ≤ k → ∀ T : ℝ,
        TendstoUniformlyOn (fun n => P (u n) j) (P β j) atTop (Icc (-T) T) := by
      intro u hu hulim
      have hshift : Tendsto (fun n => m (u n)) atTop (𝓝 (m β)) :=
        (hmK β (subset_closure hβ)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hulim,
            Eventually.of_forall (fun n => subset_closure (hu n))⟩)
      have hJets := tail_jets_tendstoUniformlyOn m hm u β hulim hshift
      intro j _hj T
      exact hJets j T
    obtain ⟨δ, hδ, hδall⟩ :=
      WeightedParameterCriterion.exists_delta_finite_order_weighted_pairs
        J β hβ P k c hc hB hLseq c' hc' hcc' ε hε
    refine ⟨δ, hδ, ?_⟩
    intro β' hβ' hclose
    have hdist : dist β' β < δ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hclose
    have hall := hδall β' hβ' hdist
    constructor
    · intro j hj y hy
      have hh := (hall j hj).1 y hy
      change Real.exp (c' * y ^ 2) *
        (|iteratedDeriv j (interfaceOrbit β').1 y - iteratedDeriv j (interfaceOrbit β).1 y| +
          |iteratedDeriv j
              (fun t => (interfaceOrbit β').2 t + Real.sqrt (β' : ℝ) * t) y -
            iteratedDeriv j
              (fun t => (interfaceOrbit β).2 t + Real.sqrt (β : ℝ) * t) y|) < ε at hh
      exact hh
    · intro j hj y hy
      have hh := (hall j hj).2 y hy
      change Real.exp (c' * y) *
        (|iteratedDeriv j (fun t => 1 - (interfaceOrbit β').1 t) y -
            iteratedDeriv j (fun t => 1 - (interfaceOrbit β).1 t) y| +
          |iteratedDeriv j (interfaceOrbit β').2 y -
            iteratedDeriv j (interfaceOrbit β).2 y|) < ε at hh
      exact hh

end GiantVortex.Midpoint

end
