module

public import GiantVortex.PrivateRawRayQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Recover the whole-ray affine equation from the produced first primitive. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateRawVolterraAffine

theorem eq_affine_of_flux {c b A : ℝ}
    (v vp D J L : ℝ → ℝ)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hDpos : ∀ x ∈ Iic c, 0 < D x)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hJzero : Tendsto J atBot (𝓝 0))
    (hv : Tendsto v atBot (𝓝 A))
    (hflux : ∀ x ∈ Iic c, (D x) ^ 2 * vp x = b + J x)
    (hLderiv : ∀ x ∈ Iic c,
      HasDerivWithinAt L ((D x ^ 2)⁻¹ * J x) (Iic c) x)
    (hLzero : Tendsto L atBot (𝓝 0)) :
    b = 0 ∧ ∀ x ∈ Iic c, v x = A + L x := by
  have hb : b = 0 := PrivateVolterraTerminal.terminal_constant_eq_zero
    v vp D J hd hDpos hDzero hJzero hv hflux
  refine ⟨hb, ?_⟩
  let F : ℝ → ℝ := fun x => v x - L x
  have hdF : ∀ x ∈ Iic c, HasDerivWithinAt F 0 (Iic c) x := by
    intro x hx
    have hs : vp x = (D x ^ 2)⁻¹ * J x := by
      have he := hflux x hx
      rw [hb, zero_add] at he
      have hn : D x ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hDpos x hx))
      calc
        vp x = (D x ^ 2)⁻¹ * ((D x ^ 2) * vp x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
        _ = (D x ^ 2)⁻¹ * J x := by rw [he]
    simpa only [F, Pi.sub_apply, hs, sub_self] using (hd x hx).fun_sub (hLderiv x hx)
  have heq : ∀ x ∈ Iic c, F x = F c := fun x hx =>
    PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic F hdF hx le_rfl
  have hlim : Tendsto F atBot (𝓝 A) := by
    simpa only [F, Pi.sub_apply, sub_zero] using hv.sub hLzero
  have hconst : Tendsto F atBot (𝓝 (F c)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Iic_mem_atBot c] with x hx
    exact (heq x hx).symm
  have hA : F c = A := tendsto_nhds_unique hconst hlim
  intro x hx
  have he := (heq x hx).trans hA
  exact sub_eq_iff_eq_add.mp he

end GiantVortex.PrivateRawVolterraAffine

end
