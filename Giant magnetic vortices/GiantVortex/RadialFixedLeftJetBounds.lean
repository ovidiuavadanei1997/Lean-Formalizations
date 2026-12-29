module

public import GiantVortex.RadialLeftLimit
import GiantVortex.GaussianPolynomialAbsorption
import GiantVortex.RadialRadiusSequence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All fixed-left value and first-derivative bounds survive the degree
limit. Constants are chosen from the compact coupling interval before the
sequence, its limit, or the fixed left location. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem exists_fixed_left_jet_bounds
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
      ∀ βs : ℕ → Ioi (0 : ℝ), (∀ j, βs j ∈ J) →
      ∀ β : ℝ, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 β) →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) (βs j) (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) (βs j) V →
        radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V),
      ∀ Φ Γ : ℝ → ℝ,
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)
      (∀ y, Tendsto (fun j => (U j).1 (R j + y)) atTop (𝓝 (Φ y))) →
      (∀ y, Tendsto (fun j => deriv (fun x => (U j).1 (R j + x)) y) atTop (𝓝 (deriv Φ y))) →
      (∀ y, Tendsto (fun j => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)) atTop (𝓝 (Γ y))) →
      (∀ y, Tendsto (fun j => deriv (fun x => (n j : ℝ) / (R j + x) * (U j).2 (R j + x)) y)
        atTop (𝓝 (deriv Γ y))) →
      ∀ L : ℝ, L₀ ≤ L →
        |Φ (-L)| + |deriv Φ (-L)| ≤ C * Real.exp (-c * L ^ 2) ∧
        |Γ (-L) - Real.sqrt β * L| ≤ C * Real.exp (-c * L ^ 2) / (1 + L) ∧
        |deriv Γ (-L) + Real.sqrt β| ≤ C * Real.exp (-c * L ^ 2) := by
  obtain ⟨Ls,hLs,cs,hcs,Cs,hCs,hscalar⟩ := core_clearing_out J hJ hJord
  obtain ⟨Lm,hLm,cm,hcm,Cm,hCm,hmag⟩ := fixed_window_magnetic J hJ hJord
  obtain ⟨D,hD,habsorb⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1
    (A := 2 * Cs) (c := cs) (d := cs / 2) (by positivity) (by linarith only [hcs])
  let L₀ := max 1 (max Ls Lm)
  let c := min (cs / 2) cm
  let C := D + Cm
  have hc : 0 < c := lt_min (half_pos hcs) hcm
  refine ⟨L₀,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _),
    c,hc,C,add_pos hD hCm,?_⟩
  intro n hn hninf βs hβJ β hβ U hU hmin Φ Γ
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)
  dsimp only
  intro hΦ hΦd hΓ hΓd L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLsL : Ls ≤ L := (le_max_left Ls Lm).trans ((le_max_right _ _).trans hL)
  have hLmL : Lm ≤ L := (le_max_right Ls Lm).trans ((le_max_right _ _).trans hL)
  have hden : 0 < 1 + L := by linarith only [hL1]
  obtain ⟨B0,hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ j, (βs j : ℝ) ≤ B := fun j =>
    (hB0 ⟨βs j,hβJ j,rfl⟩).trans (le_max_right _ _)
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf (fun j => (βs j : ℝ))
      (fun j => (βs j).property) B hB hβB U hU hmin
  have hslope := tendsto_magnetic_slope_of_degrees J hJ hJord n hn hninf βs hβJ β hβ U hU hmin
  have hweighted : |Φ (-L)| + |deriv Φ (-L)| / (1 + L) ≤ Cs * Real.exp (-cs * L ^ 2) := by
    obtain ⟨N,_hN,hcore⟩ := hscalar ⟨(1/2 : ℝ),by norm_num,by norm_num⟩
    apply le_of_tendsto ((hΦ (-L)).abs.add ((hΦd (-L)).abs.div_const (1 + L)))
    have hlarge : ∀ᶠ j in atTop, L ≤ R j ^ (1/2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hRinf).eventually
        (eventually_ge_atTop L)
    filter_upwards [hninf.eventually (eventually_ge_atTop N),hlarge,
      hRinf.eventually (eventually_gt_atTop L)] with j hj hLR hRL
    have hnonneg : 0 ≤ (U j).1 (R j - L) := ((hU j).2.2.2.1 _ (sub_pos.mpr hRL)).1
    have hreflect : |deriv (fun η => (U j).1 (R j - η)) L| =
        |deriv (fun y => (U j).1 (R j + y)) (-L)| := by
      simpa only [← sub_eq_add_neg,abs_neg] using
        congrArg abs (deriv_comp_neg (fun y => (U j).1 (R j + y)) L)
    change |(U j).1 (R j - L)| +
      |deriv (fun y => (U j).1 (R j + y)) (-L)| / (1 + L) ≤ _
    rw [abs_of_nonneg hnonneg,← hreflect]
    exact (hcore (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j) L ⟨hLsL,hLR⟩).1
  have hscalarraw : |Φ (-L)| + |deriv Φ (-L)| ≤ (1 + L) * Cs * Real.exp (-cs * L ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hweighted hden.le
    have hcancel : (1 + L) * (|Φ (-L)| + |deriv Φ (-L)| / (1 + L)) =
        (1 + L) * |Φ (-L)| + |deriv Φ (-L)| := by
      field_simp [ne_of_gt hden]
    rw [hcancel] at hm
    have hnonneg := mul_nonneg (show 0 ≤ L by linarith only [hL1]) (abs_nonneg (Φ (-L)))
    nlinarith only [hm,hnonneg]
  have hbracket : 1 + L ≤ 2 * Real.sqrt (1 + L ^ 2) := by
    have h1 : 1 ≤ Real.sqrt (1 + L ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg L])
    have h2 : L ≤ Real.sqrt (1 + L ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [h1,h2]
  have hccs : c ≤ cs / 2 := min_le_left _ _
  have hccm : c ≤ cm := min_le_right _ _
  have hecs : Real.exp (-(cs / 2) * L ^ 2) ≤ Real.exp (-c * L ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hccs,sq_nonneg L])
  have hecm : Real.exp (-cm * L ^ 2) ≤ Real.exp (-c * L ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hccm,sq_nonneg L])
  have hscalarfinal : |Φ (-L)| + |deriv Φ (-L)| ≤ C * Real.exp (-c * L ^ 2) := by
    calc
      _ ≤ (1 + L) * Cs * Real.exp (-cs * L ^ 2) := hscalarraw
      _ ≤ (2 * Cs) * Real.sqrt (1 + L ^ 2) ^ 1 * Real.exp (-cs * L ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbracket hCs.le) (Real.exp_pos (-cs * L ^ 2)).le
        simpa only [pow_one,mul_assoc,mul_comm,mul_left_comm] using hm
      _ ≤ D * Real.exp (-(cs / 2) * L ^ 2) := habsorb L
      _ ≤ C * Real.exp (-c * L ^ 2) := mul_le_mul
        (le_add_of_nonneg_right hCm.le) hecs (Real.exp_pos _).le (add_pos hD hCm).le
  obtain ⟨N,_hN,hfixed⟩ := hmag L hLmL
  have hrecip (a : ℝ) : Tendsto (fun j => a / R j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hRinf).const_mul a
  have hmagvalue : |Γ (-L) - Real.sqrt β * L| ≤ Cm * (Real.exp (-cm * L ^ 2) / (1 + L)) := by
    have hright : Tendsto (fun j => Cm * (L ^ 2 / R j + Real.exp (-cm * L ^ 2) / (1 + L)))
        atTop (𝓝 (Cm * (Real.exp (-cm * L ^ 2) / (1 + L)))) := by
      simpa only [zero_add] using
        ((hrecip (L ^ 2)).add_const (Real.exp (-cm * L ^ 2) / (1 + L))).const_mul Cm
    apply le_of_tendsto_of_tendsto ((hΓ (-L)).sub (hslope.mul_const L)).abs hright
    filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
    exact (hfixed (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)).2.2.1
  have hmagderiv : |deriv Γ (-L) + Real.sqrt β| ≤ Cm * Real.exp (-cm * L ^ 2) := by
    have hright : Tendsto (fun j => Cm * (L / R j + Real.exp (-cm * L ^ 2)))
        atTop (𝓝 (Cm * Real.exp (-cm * L ^ 2))) := by
      simpa only [zero_add] using ((hrecip L).add_const (Real.exp (-cm * L ^ 2))).const_mul Cm
    apply le_of_tendsto_of_tendsto ((hΓd (-L)).add hslope).abs hright
    filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
    exact (hfixed (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)).2.2.2
  have hcommon : Cm * Real.exp (-cm * L ^ 2) ≤ C * Real.exp (-c * L ^ 2) :=
    mul_le_mul (le_add_of_nonneg_left hD.le) hecm (Real.exp_pos _).le (add_pos hD hCm).le
  refine ⟨hscalarfinal,?_,hmagderiv.trans hcommon⟩
  calc
    _ ≤ Cm * (Real.exp (-cm * L ^ 2) / (1 + L)) := hmagvalue
    _ = (Cm * Real.exp (-cm * L ^ 2)) / (1 + L) := by ring
    _ ≤ C * Real.exp (-c * L ^ 2) / (1 + L) := div_le_div_of_nonneg_right hcommon hden.le

end GiantVortex.RadialCompactness
end
