module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The square-root symbol at a regular singular endpoint. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.SingularSqrt

theorem correction_identity {A B C u : ℝ} (hA : 0 < A) (hu : 0 < u)
    (hW : 0 ≤ A + (B + C * u ^ 2) * u ^ 2) :
    (Real.sqrt (A / u ^ 2 + B + C * u ^ 2) - Real.sqrt A / u) / u =
      (B + C * u ^ 2) / (Real.sqrt (A + (B + C * u ^ 2) * u ^ 2) + Real.sqrt A) := by
  have heq : A / u ^ 2 + B + C * u ^ 2 = (A + (B + C * u ^ 2) * u ^ 2) / u ^ 2 := by
    field_simp
    ring
  rw [heq, Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu.le]
  have hd : Real.sqrt (A + (B + C * u ^ 2) * u ^ 2) + Real.sqrt A ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hA))
  have hs := Real.sq_sqrt hW
  have ha := Real.sq_sqrt hA.le
  field_simp [hu.ne', hd]
  rw [mul_comm (B + C * u ^ 2) (u ^ 2)] at hs
  nlinarith only [hs, ha]

theorem correction_tendsto {A : ℝ} (hA : 0 < A) (B C : ℝ) :
    Tendsto (fun u : ℝ =>
      (Real.sqrt (A / u ^ 2 + B + C * u ^ 2) - Real.sqrt A / u) / u)
      (𝓝[>] 0) (𝓝 (B / (2 * Real.sqrt A))) := by
  have hw : Tendsto (fun u : ℝ => A + (B + C * u ^ 2) * u ^ 2) (𝓝 0) (𝓝 A) := by
    convert (show Continuous (fun u : ℝ => A + (B + C * u ^ 2) * u ^ 2) by fun_prop).tendsto 0 using 1
    simp
  have hb : Tendsto (fun u : ℝ => B + C * u ^ 2) (𝓝 0) (𝓝 B) := by
    convert (show Continuous (fun u : ℝ => B + C * u ^ 2) by fun_prop).tendsto 0 using 1
    simp
  have hd : Real.sqrt A + Real.sqrt A ≠ 0 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hA))
  have ht := hb.div (hw.sqrt.add_const (Real.sqrt A)) hd
  rw [← two_mul] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  have hp : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < A + (B + C * u ^ 2) * u ^ 2 :=
    (hw.eventually (lt_mem_nhds hA)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hp] with u hu hwu
  exact (correction_identity hA hu hwu.le).symm

theorem correction_isBigO {A : ℝ} (hA : 0 < A) (B C : ℝ) :
    (fun u : ℝ => Real.sqrt (A / u ^ 2 + B + C * u ^ 2) - Real.sqrt A / u)
      =O[𝓝[>] 0] (fun u => u) := by
  apply Asymptotics.isBigO_of_div_tendsto_nhds
    (c := B / (2 * Real.sqrt A))
  · filter_upwards [self_mem_nhdsWithin] with u hu hz
    exact False.elim (hu.ne' hz)
  · exact correction_tendsto hA B C

end GiantVortex.SingularSqrt
end
