module

public import GiantVortex.InverseRadiusLimits
import GiantVortex.PrivateScalarRecessiveClassification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Unrestricted finite-origin scalar classification from the value ratio alone. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarOriginClassification
open InverseRadius

theorem scale_eq_on_Ioc_of_origin_ratio {L A : ℝ} (hL : 0 < L)
    (V f fp g gp : ℝ → ℝ) (hV : ContinuousOn V (Ioc 0 L))
    (hf : ∀ u ∈ Ioc 0 L, HasDerivWithinAt f (fp u) (Ioc 0 L) u)
    (hfp : ∀ u ∈ Ioc 0 L, HasDerivWithinAt fp (V u * f u) (Ioc 0 L) u)
    (hg : ∀ u ∈ Ioc 0 L, HasDerivWithinAt g (gp u) (Ioc 0 L) u)
    (hgp : ∀ u ∈ Ioc 0 L, HasDerivWithinAt gp (V u * g u) (Ioc 0 L) u)
    (hgpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < g u)
    (hgzero : Tendsto (fun u => g u / u) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hratio : Tendsto (fun u => f u / g u) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    ∀ u ∈ Ioc 0 L, f u = A * g u ∧ fp u = A * gp u := by
  have hc : ContinuousOn coordinate (Iic (-L⁻¹)) := by
    intro x hx
    exact (coordinate_hasDerivAt
      (hx.trans_lt (neg_neg_of_pos (inv_pos.mpr hL))).ne).continuousAt.continuousWithinAt
  have hscaled := PrivateScalarRecessiveClassification.scale_eq_on_ray_of_eventually_pos
    (fun x => coordinate x ^ 4 * V (coordinate x))
    (value f) (firstJet f fp) (value g) (firstJet g gp)
    ((hc.pow 4).mul (hV.comp hc (coordinate_mapsTo hL)))
    (fun x hx => value_hasDerivWithinAt hL hx (hf _ (coordinate_mapsTo hL hx)))
    (fun x hx => firstJet_equation hL hx (hf _ (coordinate_mapsTo hL hx))
      (hfp _ (coordinate_mapsTo hL hx)))
    (fun x hx => value_hasDerivWithinAt hL hx (hg _ (coordinate_mapsTo hL hx)))
    (fun x hx => firstJet_equation hL hx (hg _ (coordinate_mapsTo hL hx))
      (hgp _ (coordinate_mapsTo hL hx)))
    (value_eventually_pos hgpos) (value_tendsto_zero hgzero) (ratio_tendsto hratio)
  intro u hu
  have hs := hscaled (coordinate u) (coordinate_mem_ray hu)
  have hval : f u = A * g u := by
    have hv : u⁻¹ * f u = A * (u⁻¹ * g u) := by
      simpa only [value, coordinate, inv_neg, inv_inv, neg_neg] using hs.1
    apply mul_left_cancel₀ (inv_ne_zero hu.1.ne')
    simpa only [mul_left_comm A] using hv
  have hj : u * fp u - f u = A * (u * gp u - g u) := by
    simpa only [firstJet, coordinate_involutive] using hs.2
  refine ⟨hval, mul_left_cancel₀ hu.1.ne' ?_⟩
  nlinarith only [hj, hval]

end GiantVortex.ScalarOriginClassification
end
