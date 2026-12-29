module

public import GiantVortex.InterfaceLeftGaussian
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.HalfLineGaussianDecay

/-! Uniform Gaussian smallness of the manuscript's phase-centred boundary
interval. The fixed relative half-width is one half. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_phase_cutoff (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 2 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ β ∈ J, ∀ C : ℝ,
      |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
      |C| * H ≤ ε/3 := by
  obtain ⟨b, _a, hb, _ha, _hba, hbβ⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  have ht : Tendsto (fun x : ℝ => (3/2*H)*Real.exp (-(Real.sqrt (b/2)/2)*(x^2-4))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul, mul_zero, show (2:ℝ)^2=4 by norm_num] using
      (HalfLineGaussian.tendsto_weight_zero (div_pos (Real.sqrt_pos.mpr (div_pos hb (by norm_num)))
        (by norm_num)) (show (0:ℝ) ≤ 0 from le_rfl) 2).const_mul (3/2*H)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < ε/3 from div_pos hε (by norm_num)))
  refine ⟨max 2 A, le_max_left _ _, fun K hK β hβ C hC => ?_⟩
  have hsmall : (interfaceOrbit β).1 (-K) ≤ Real.exp (-(Real.sqrt (b/2)/2)*(K^2-4)) := by
    simpa only [neg_sq, show -(Real.sqrt (b/2)/2)*(K^2-4) = -Real.sqrt (b/2)*(K^2-4)/2 by ring] using
      (InterfaceLeftGaussian.scalar_left_gaussian hb (hbβ β (subset_closure hβ))
        (((interfaceOrbit_characterization β).1 _).mpr rfl) (-K)
        (by linarith only [(le_max_left 2 A).trans hK]))
  have hCb : |C| ≤ (3/2:ℝ)*(interfaceOrbit β).1 (-K) := by
    linarith only [abs_sub_abs_le_abs_sub C ((interfaceOrbit β).1 (-K)), hC,
      abs_of_pos ((interfaceOrbit_characterization β).2.1 (-K)).1]
  exact (mul_le_mul_of_nonneg_right (hCb.trans
    (mul_le_mul_of_nonneg_left hsmall (by norm_num))) hH).trans
    ((show (3/2*Real.exp (-(Real.sqrt (b/2)/2)*(K^2-4)))*H =
        (3/2*H)*Real.exp (-(Real.sqrt (b/2)/2)*(K^2-4)) by ring).trans_le
      (hA K ((le_max_right _ _).trans hK)).le)

end GiantVortex.NonlinearLeft
end
