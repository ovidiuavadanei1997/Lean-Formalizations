module

public import GiantVortex.HalfLineNonlinearLeftSources
public import GiantVortex.HalfLineGreenSubtraction
public import GiantVortex.HalfLineMagneticDifference
public import GiantVortex.HalfLineGaussianForcing

/-! Unique weighted response pairs for the actual nonlinear sources. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open HalfLineC1 ScalarReductionOfOrder

theorem existsUnique_halfLine_response {K c p B BG β : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c / 2) * K ^ 2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG * (1+(x : ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    ∀ φ h : Jet K w dw,
      let Fs := extend (scalarSourceMap β G (value φ) (value h))
      let Fm := extend (magneticSourceMap G (value φ) (value h))
      ∃! z : Jet K w dw × Jet K w dw, ∀ x : Ici K,
        value z.1 x = ScalarHalfLine.response d (companion d K) Fs K x ∧
        value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm s := by
  intro ha w dw φ h Fs Fm
  obtain ⟨As, Am, hAs, hAm, hFs, hFm⟩ := halfLine_source_bounds hK hc
    (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])) hBG hβ G hG φ h
  obtain ⟨zs, hzs, _⟩ := ScalarHalfLine.exists_scalar_response_jet hK hc hp hcut hB hAs
    hd hdp hdK hpos hratio hjet Fs.continuous.continuousOn
    (HalfLineGaussian.forcing_bound_extend ha _ hFs)
  obtain ⟨zm, hzm, _⟩ := GaussianHalfLine.exists_magnetic_green_jet hc hK hcut hAm
    Fm.continuous.continuousOn (HalfLineGaussian.forcing_bound_extend ha _ hFm)
  exact ⟨(zs, zm), fun x => ⟨(hzs x).1, (hzm x).1⟩, fun z hz => Prod.ext
    (ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      (fun x => (hz x).1.trans (hzs x).1.symm))
    (ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      (fun x => (hz x).2.trans (hzm x).1.symm))⟩

end GiantVortex.NonlinearLeft
end
