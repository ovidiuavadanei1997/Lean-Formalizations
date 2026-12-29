module

public import GiantVortex.Frozen.CoreClearingOutV1
public import GiantVortex.Frozen.FixedWindowMagneticV1
public import GiantVortex.RadialMagneticSlopeSequence
import GiantVortex.RadialRadiusSequence
import GiantVortex.GaussianLeftLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Left normalization of one common radial limit. At each fixed inward
distance the degree tends to infinity first. The surviving Gaussian error
is then sent to zero by taking the inward distance to infinity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem left_endpoints_of_pointwise_radial_limit
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) (hJord : OrdConnected J)
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (βs : ℕ → Ioi (0 : ℝ)) (hβJ : ∀ j, βs j ∈ J)
    (β : ℝ) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 β))
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V)
    (Φ Γ : ℝ → ℝ) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)
    (∀ y, Tendsto (fun j => (U j).1 (R j + y)) atTop (𝓝 (Φ y))) →
    (∀ y, Tendsto (fun j => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)) atTop (𝓝 (Γ y))) →
    Tendsto Φ atBot (𝓝 0) ∧
      Tendsto (fun y => Γ y + Real.sqrt β * y) atBot (𝓝 0) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)
  dsimp only
  intro hΦ hΓ
  obtain ⟨B0,hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ j, (βs j : ℝ) ≤ B := fun j =>
    (hB0 ⟨βs j,hβJ j,rfl⟩).trans (le_max_right _ _)
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf (fun j => (βs j : ℝ))
      (fun j => (βs j).property) B hB hβB U hU hmin
  have hslope := tendsto_magnetic_slope_of_degrees J hJ hJord n hn hninf βs hβJ β hβ U hU hmin
  obtain ⟨Ls,hLs,cs,hcs,Cs,hCs,hscalar⟩ := core_clearing_out J hJ hJord
  obtain ⟨Lm,hLm,cm,hcm,Cm,hCm,hmag⟩ := fixed_window_magnetic J hJ hJord
  constructor
  · apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := Ls) (C := Cs) hcs
    intro L hL
    have hL0 : 0 < L := hLs.trans_le hL
    obtain ⟨N,_hN,hcore⟩ := hscalar ⟨(1/2 : ℝ),by norm_num,by norm_num⟩
    apply le_of_tendsto (hΦ (-L)).abs
    have hlarge : ∀ᶠ j in atTop, L ≤ R j ^ (1/2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hRinf).eventually
        (eventually_ge_atTop L)
    filter_upwards [hninf.eventually (eventually_ge_atTop N),hlarge,
      hRinf.eventually (eventually_gt_atTop L)] with j hj hLR hRL
    have hr : 0 < R j - L := sub_pos.mpr hRL
    have hnonneg : 0 ≤ (U j).1 (R j - L) := ((hU j).2.2.2.1 _ hr).1
    have hbound := (hcore (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j) L ⟨hL,hLR⟩).1
    have hterm : 0 ≤ |deriv (fun η => (U j).1 (R j - η)) L| / (1 + L) :=
      div_nonneg (abs_nonneg _) (by linarith only [hL0])
    change |(U j).1 (R j - L)| ≤ Cs * Real.exp (-cs * L ^ 2)
    rw [abs_of_nonneg hnonneg]
    exact (le_add_of_nonneg_right hterm).trans hbound
  · apply ProfileCompactness.tendsto_zero_atBot_of_fixed_gaussian_bound (L := Lm) (C := Cm) hcm
    intro L hL
    have hL0 : 0 < L := hLm.trans_le hL
    obtain ⟨N,_hN,hfixed⟩ := hmag L hL
    have hrecip : Tendsto (fun j => L ^ 2 / R j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hRinf).const_mul (L ^ 2)
    have hleft := ((hΓ (-L)).sub (hslope.mul_const L)).abs
    have hright : Tendsto
        (fun j => Cm * (L ^ 2 / R j + Real.exp (-cm * L ^ 2) / (1 + L))) atTop
        (𝓝 (Cm * (Real.exp (-cm * L ^ 2) / (1 + L)))) := by
      simpa only [zero_add] using
        (hrecip.add_const (Real.exp (-cm * L ^ 2) / (1 + L))).const_mul Cm
    have hbound : |Γ (-L) - Real.sqrt β * L| ≤ Cm * (Real.exp (-cm * L ^ 2) / (1 + L)) := by
      apply le_of_tendsto_of_tendsto hleft hright
      filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
      exact (hfixed (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)).2.2.1
    have hdiv : Real.exp (-cm * L ^ 2) / (1 + L) ≤ Real.exp (-cm * L ^ 2) :=
      div_le_self (Real.exp_pos _).le (by linarith only [hL0])
    simpa only [mul_neg,← sub_eq_add_neg] using
      hbound.trans (mul_le_mul_of_nonneg_left hdiv hCm.le)

end GiantVortex.RadialCompactness
end
