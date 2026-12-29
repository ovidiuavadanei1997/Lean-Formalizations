module

public import GiantVortex.InterfaceWKBTails
public import GiantVortex.InterfaceWKBModelDecay
public import GiantVortex.TerminalWKBRayNormalizedRepresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual canonical limiting branch has the bounded Volterra
representation and remote-tail data required by finite-window comparison. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GiantVortex.InterfaceWKB
open TerminalWKB

theorem exists_uniform_volterra_representation (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ β ∈ J,
    let p := fun η => sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    let E := fun η => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
      (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η
    let q := rightExtension L p
    let H := rightExtension L E
    ∀ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) → (∀ x ∈ Ici L, 0 < d x) →
      (∀ x ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) x =
        ((interfaceOrbit β).2 (-x) ^ 2 - (β : ℝ) + (β : ℝ) * (interfaceOrbit β).1 (-x) ^ 2) * d x) →
      Tendsto (fun x => d x / FiniteWeber.model p L (-1) 1 x) atTop (𝓝 1) →
      Continuous q ∧ (∀ x, 0 < q x) ∧ Continuous H ∧
      (∀ M, L ≤ M → IntegrableOn (fun x => |H x| / q x) (Ici M) ∧
        (∫ x in Ici M, |H x| / q x) ≤ C / (2 * M ^ 2)) ∧
      ∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ 2 f (Ici L) ∧
        (∀ x ∈ Ici L, d x = FiniteWeber.model p L (-1) 1 x * f x) ∧
        (∀ x ∈ Ici L, f x = 1 + rayValue q H f L x) ∧
        (∀ x ∈ Ici L, derivWithin f (Ici L) x = raySlope q H f L x) ∧
        (∀ x, |f x| ≤ 2) := by
  obtain ⟨C, hC, htail⟩ := exists_uniform_defect_tail J hJ
  refine ⟨max 2 (4 * C + 1), le_max_left _ _, C, hC, ?_⟩
  intro L hL β hβ
  dsimp only
  let p := fun η => sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  let E := fun η => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
    (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η
  intro d hd hdpos hdODE hdnorm
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLc : 4 * C + 1 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := zero_lt_two.trans_le hL2
  have hp := (limiting_momentum_properties β hL2).1
  have hp0 : ∀ x ∈ Ici L, 0 < p x :=
    fun x hx => ((limiting_momentum_properties β hL2).2 x hx).1
  obtain ⟨hE, hmass⟩ := htail β hβ L hL2
  have hode : ∀ x ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) x / p x + E x) * d x := by
    intro x hx
    have hsq : p x ^ 2 = (interfaceOrbit β).2 (-x) ^ 2 - (β : ℝ) :=
      sq_sqrt (sqrt_pos.mp (hp0 x hx)).le
    rw [hdODE x hx]
    dsimp only [E]
    rw [hsq]
    ring
  obtain ⟨f, hf, hf2, hdF, hfix, hderiv, _he, hb⟩ :=
    exists_correction_of_normalized_solution_on_ray hp hp0 hE (hmass L le_rfl).1
      hd hdpos hode (limiting_model_tendsto_zero β hL2) hdnorm
  refine ⟨continuous_rightExtension hp.continuousOn, rightExtension_pos hp0,
    continuous_rightExtension hE, ?_, f, hf, hf2, hdF, hfix, hderiv, ?_⟩
  · intro M hM
    have heq : EqOn (fun x => |rightExtension L E x| / rightExtension L p x)
        (fun x => |E x| / p x) (Ici M) := by
      intro x hx
      dsimp only
      rw [rightExtension_eq E (hM.trans hx), rightExtension_eq p (hM.trans hx)]
    exact ⟨(hmass M hM).1.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ici,
      (setIntegral_congr_fun measurableSet_Ici (fun _ hx => heq hx)).le.trans (hmass M hM).2.2⟩
  · have hc : C / L ^ 2 ≤ (1 / 4 : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr
      nlinarith only [hL2, hLc, sq_nonneg (L - 1)]
    have hm : (∫ s in Ici L, |E s| / p s) / 2 ≤ (1 / 4 : ℝ) := by
      have ht := (hmass L le_rfl).2.2
      rw [← div_div C 2 (L ^ 2), div_right_comm] at ht
      linarith only [ht, hc]
    have he : exp ((∫ s in Ici L, |E s| / p s) / 2) ≤ 2 := calc
      _ ≤ exp (1 / 4) := exp_le_exp.mpr hm
      _ ≤ 1 / (1 - 1 / 4) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
    exact fun x => (show |f x| ≤ exp ((∫ s in Ici L, |E s| / p s) / 2) from hb x).trans he

end GiantVortex.InterfaceWKB
end
