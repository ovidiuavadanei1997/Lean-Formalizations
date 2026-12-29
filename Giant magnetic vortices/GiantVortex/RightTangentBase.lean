module

public import GiantVortex.RightTangentData
import GiantVortex.RightTangentIntegral
import GiantVortex.RightTangentJet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! At zero deviation, uniqueness in the same contraction ball identifies
the full canonical tail. Its affine Cauchy data use the original Higgs field. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem zero_mem_disk : (0 : ℝ × ℝ) ∈ disk := by norm_num [disk]

private theorem weighted_of_ratio {f : ℝ → ℝ} {a q : ℝ} (ha : 0 < a)
    (ht : Tendsto (fun y : ℝ => f y / (a * Real.exp (-q*y))) atTop (𝓝 1)) :
    Tendsto (fun y : ℝ => Real.exp (q*y) * f y) atTop (𝓝 a) := by
  have he := ht.const_mul a
  rw [mul_one] at he
  refine he.congr' (Eventually.of_forall fun y => ?_)
  rw [neg_mul, Real.exp_neg]
  field_simp [ha.ne',Real.exp_ne_zero]

theorem limits_of_ratios {g h : ℝ} (hp : 0 < g ∧ 0 < h)
    (ht : Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
      (g * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
      (h * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) :
    limits β g h :=
  ⟨weighted_of_ratio hp.1 ht.1,weighted_of_ratio hp.2 ht.2⟩

@[expose] def basePoint (T : ℝ × ℝ → ExteriorC2Space β K) : Prop :=
  atInterface (T 0) ∧ cauchyTrace (T 0) =
    ![(interfaceOrbit β).1 K, (interfaceOrbit β).2 K,
      deriv (interfaceOrbit β).1 K, deriv (interfaceOrbit β).2 K]

theorem uniform_base_point (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ D : ℝ, 0 < D ∧ ∀ β ∈ J, ∀ K : Ioi (0:ℝ), 1 ≤ (K:ℝ) →
      ∀ g h b : ℝ, limits β g h → D ≤ b → ∀ T, chartOn β K none (g,h) b T → basePoint T := by
  obtain ⟨D,hD,hbound⟩ := uniform_interface_jets J hJ
  refine ⟨D,hD,?_⟩
  intro β hβ K hK g h b hl hb T hT
  obtain ⟨u,hu,he⟩ := hbound β hβ K hK
  have eq := (hT.2.2 0 zero_mem_disk).2.2 u (hu.trans hb)
    (by rw [add_zero]; exact interface_volterra hK hl he)
  have he' : atInterface (T 0) := eq ▸ he
  refine ⟨he',?_⟩
  let y : Ici (K:ℝ) := ⟨K,le_rfl⟩
  obtain ⟨hg₀,hh₀,hg₁,hh₁⟩ := he' y
  unfold cauchyTrace
  dsimp only
  rw [hh₀,hg₀,hh₁,hg₁,sub_sub_cancel,neg_neg]

end GiantVortex.RightTail
end
