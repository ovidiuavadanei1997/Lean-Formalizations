module

public import GiantVortex.TerminalWKBRayExtension

/-! Joint parameter continuity of the literal constant extension from a right ray. -/

public section
open Set
namespace GiantVortex.TerminalWKB

theorem continuous_rightExtension_family {A : Type*} [TopologicalSpace A]
    {L : ℝ} (f : A → ℝ → ℝ)
    (hf : Continuous (fun z : A × Ici L => f z.1 z.2)) :
    Continuous (fun z : A × ℝ => rightExtension L (f z.1) z.2) := by
  exact hf.comp (continuous_fst.prodMk
    ((continuous_const.max continuous_snd).subtype_mk (fun z => le_max_left L z.2)))

end GiantVortex.TerminalWKB
end
