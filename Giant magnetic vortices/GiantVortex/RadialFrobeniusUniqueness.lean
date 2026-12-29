module

public import GiantVortex.RadialFrobeniusClassicalJets
import GiantVortex.ScalarOriginClassification

/-! Every classical regular-origin competitor is the Frobenius branch times its value coefficient. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_classification (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) {L c : ℝ} (hL : 0 < L)
    (f fp : ℝ → ℝ)
    (hf : ∀ u ∈ Ioc 0 L, HasDerivWithinAt f (fp u) (Ioc 0 L) u)
    (hfp : ∀ u ∈ Ioc 0 L, HasDerivWithinAt fp
      ((((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) * f u) (Ioc 0 L) u)
    (hvalue : Tendsto (fun u => f u / u ^ ((n : ℝ) + 1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    ∀ u ∈ Ioc 0 L, f u = c * branch n a b u ∧ fp u = c * deriv (branch n a b) u := by
  apply ScalarOriginClassification.scale_eq_on_Ioc_of_origin_ratio hL
    (fun u => ((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2)
    f fp (branch n a b) (deriv (branch n a b))
    ((potential_continuousOn n a b).mono (fun _ hu => hu.1)) hf hfp
    (fun _ hu => (branch_hasDerivAt n a b hu.1).hasDerivWithinAt)
    (fun _ hu => (branch_deriv_hasDerivAt n a b hu.1).hasDerivWithinAt)
    ((branch_eventually_pos n a b).mono (fun _ h => h.1))
    (branch_div_radius_tendsto_zero n hn a b)
  have hlim := hvalue.div (branch_frobenius_limit n a b) one_ne_zero
  apply (show Tendsto
    (fun u => (f u / u ^ ((n : ℝ) + 1 / 2)) /
      (branch n a b u / u ^ ((n : ℝ) + 1 / 2))) (𝓝[>] (0 : ℝ)) (𝓝 c) from
      by simpa only [Pi.div_def, div_one] using hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact div_div_div_cancel_right₀ (ne_of_gt (Real.rpow_pos_of_pos hu _)) _ _

end GiantVortex.RadialFrobenius
end
