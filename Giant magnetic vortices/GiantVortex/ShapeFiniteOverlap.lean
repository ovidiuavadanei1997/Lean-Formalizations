module

public import GiantVortex.ShapeFamily
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
import GiantVortex.ShapeMatching
import GiantVortex.ShapeWeberValue
import GiantVortex.Frozen.FiniteWeberFrameV1
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Shape

/-- Finite Weber expansion and matching in one basis, uniformly over actual
minimizers. The coefficient is still normalized with the finite slope. -/
theorem finite_overlap (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (ho : OrdConnected J) :
      ∃ Ctail : J → ℝ, (∀ β, 0 < Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ C : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ α : Ioo (0 : ℝ) (1 / 3), ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∃ hM : 2 ≤ M, ∀ β : J, ∀ n : ℕ, ∀ hn : M ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n (β.1 : ℝ) U,
        ∀ hm : (∀ V, RadialAdmissible n (β.1 : ℝ) V →
          radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
        let R := radialMagneticRadius (hM.trans hn) β.1.property.1 hU hm
        let b := 2 * (n : ℝ) / R ^ 2
        L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
        ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
          ∃ A r : ℝ, |A / Ctail β - 1| ≤ C / L ^ 2 + δ ∧
            |r| ≤ C / L ^ 2 ∧ U.1 (R + y) = A * |y| ^ (((β.1 : ℝ) / b - 1) / 2) *
              Real.exp (-b * y ^ 2 / 2) * (1 + r) := by
  obtain ⟨Ctail, _, ⟨a, ha, hlo⟩, ht, Lc, _, Cc, _hc, hcoeff⟩ :=
    matched_coefficients J hJ ho
  obtain ⟨Lw, _, Cw, hw, hweber⟩ := weber_value_on_common_domain J hJ ho
  obtain ⟨Lf, _, _, _, hframe⟩ := finite_weber_frame J hJ ho
  refine ⟨Ctail, fun β => ha.trans_le (hlo β), ht, max Lf (max Lw Lc),
    max Cw Cc, hw.trans_le (le_max_left _ _), ?_⟩
  intro L hL α δ hδ
  obtain ⟨t, hα, ht⟩ := exists_between α.property.2
  let αhat : Ioo (0 : ℝ) (1 / 3) := ⟨t, α.property.1.trans hα, ht⟩
  obtain ⟨Nf, hNf, hf⟩ := hframe ⟨t, α.property.1.trans hα, by linarith only [ht]⟩
    L ((le_max_left _ _).trans hL)
  have hl := (le_max_right _ _).trans hL
  obtain ⟨Nw, hw⟩ := hweber L ((le_max_left _ _).trans hl) α αhat hα
  let N := max Nf Nw
  have hN : 2 ≤ N := hNf.trans (le_max_left _ _)
  let P := fun (β : J) (n : ℕ) (U : (ℝ → ℝ) × (ℝ → ℝ)) (R : ℝ) =>
    let b := 2 * (n : ℝ) / R ^ 2
    L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
    ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
      ∃ A r : ℝ, |A / Ctail β - 1| ≤ max Cw Cc / L ^ 2 + δ ∧
        |r| ≤ max Cw Cc / L ^ 2 ∧ U.1 (R + y) = A * |y| ^ (((β.1 : ℝ) / b - 1) / 2) *
          Real.exp (-b * y ^ 2 / 2) * (1 + r)
  apply uniform_of_all_families J N hN P
  intro U hU hmin
  have hfam := fun (β : J) (n : Ici N) =>
    hf β.1 β.property n ((le_max_left _ _).trans n.property) (U β n) (hU β n) (hmin β n)
  choose d g ed eg hd using (fun (β : J) (n : Ici N) => (hfam β n).2.2.2)
  have hreg := fun β n => And.intro (hd β n).1 (hd β n).2.1
  have hode := fun β n => fun η hη =>
    And.intro ((hd β n).2.2.2.2.1 η hη).1 ((hd β n).2.2.2.2.1 η hη).2.1
  have hterm := fun β n =>
    And.intro (hd β n).2.2.2.2.2.1 (And.intro (hd β n).2.2.2.2.2.2.1
      (And.intro (hd β n).2.2.2.2.2.2.2.1
        ((hd β n).2.2.2.2.1 L ⟨le_rfl, (hfam β n).1.le⟩).2.2.1))
  obtain ⟨⟨A₀, hlim, hsep⟩, hclose⟩ := hcoeff L ((le_max_right _ _).trans hl)
    αhat N hN U hU hmin d g hreg hode hterm
  obtain ⟨M, hM⟩ := hw N (le_max_right _ _) hN U hU hmin d g hreg hode hterm A₀ hlim hsep
  obtain ⟨K, hK⟩ := hclose δ hδ
  refine ⟨max M K, ?_⟩
  intro β n hn
  obtain ⟨hlm, hmr, hval⟩ := hM β n ((le_max_left _ _).trans hn)
  refine ⟨hlm, hmr, ?_⟩
  intro y hy hy'
  obtain ⟨r, hr, he⟩ := hval y hy hy'
  exact ⟨_, r, (hK β n ((le_max_right _ _).trans hn)).trans
    (add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) le_rfl),
    hr.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), he⟩

end GiantVortex.Shape
end
