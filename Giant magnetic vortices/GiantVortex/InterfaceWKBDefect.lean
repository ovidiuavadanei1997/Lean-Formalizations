module

public import GiantVortex.InterfaceWKBSymbolBounds
import GiantVortex.RadialFiniteWeberWeightedMajorant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The actual limiting WKB defect is continuous and has a uniform cubic majorant. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_defect_bound (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ L : ℝ, 2 ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let E := fun t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin p (Ici L) t) ^ 2 / p t ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) t / p t
      ContinuousOn E (Ici L) ∧ ∀ η ∈ Ici L, |E η| / p η ≤ C / η ^ 3 := by
  obtain ⟨K, A, B, hK, hA, hB, hb⟩ := exists_uniform_symbol_bounds J hJ
  refine ⟨4 * A * K + 4 ^ 2 * K ^ 3 + B * K ^ 2, by positivity, fun β hβ L hL => ?_⟩
  exact
    let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    let hp := limiting_momentum_properties β hL
    let hp₁ : ContDiffOn ℝ 1 (derivWithin p (Ici L)) (Ici L) :=
      hp.1.derivWithin (uniqueDiffOn_Ici L) (by norm_num)
    let hp₂ : ContDiffOn ℝ 0 (derivWithin (derivWithin p (Ici L)) (Ici L)) (Ici L) :=
      hp₁.derivWithin (uniqueDiffOn_Ici L) (by norm_num)
    let hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    let hΦ := (hU.1.comp contDiff_id.neg).continuous.continuousOn (s := Ici L)
    ⟨((continuousOn_const.mul (hΦ.pow 2)).sub
        ((continuousOn_const.mul (hp₁.continuousOn.pow 2)).div (hp.1.continuousOn.pow 2)
          (fun t ht => pow_ne_zero 2 (hp.2 t ht).1.ne'))).add
        ((continuousOn_const.mul hp₂.continuousOn).div hp.1.continuousOn
          (fun t ht => (hp.2 t ht).1.ne')),
      fun η hη =>
        let hd := hb β hβ L hL η hη
        (RadialFiniteWeber.error_le_three_terms hd.1 β.property.1.le).trans
          (RadialFiniteWeber.weighted_three_term_bound (zero_lt_two.trans_le (hL.trans hη))
            hd.1 hd.2.1 β.property.1.le β.property.2.le hK.le hA.le (by norm_num) hB.le
            hd.2.2.2.2 hd.2.2.1 hd.2.2.2.1)⟩

end GiantVortex.InterfaceWKB
end
