module

public import GiantVortex.HalfLineScalarBoundaryCharacterization
public import GiantVortex.HalfLineMagneticBoundaryCharacterization
public import GiantVortex.HalfLineNonlinearLeftSources
public import GiantVortex.HalfLineGaussianForcing

/-! Full intrinsic nonlinear half-line ODE and boundary characterization. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open HalfLineC1 ScalarReductionOfOrder

theorem halfLine_integral_iff_nonlinear_boundary {K c p B β C : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp ((β*x^2-β)*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hdlim : Tendsto d atTop (𝓝 0))
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let G : C(Ici K, ℝ) := ⟨fun x => Real.sqrt β*(x:ℝ), continuous_const.mul continuous_subtype_val⟩
    ∀ φ g : Jet K w dw,
    let Fs := extend (scalarSourceMap β G (value φ) (value g))
    let Fm := extend (magneticSourceMap G (value φ) (value g))
    (∀ x : Ici K,
      value φ x = C*d x+ScalarHalfLine.response d (companion d K) Fs K x ∧
      value g x = ∫ s in Ici (x:ℝ), (s-x)*Fm s) ↔
    (value φ ⟨K,le_rfl⟩ = C ∧
      (∃ v q : ℝ → ℝ,
        (∀ x : Ici K, v x = velocity φ x ∧ q x = Real.sqrt β+velocity g x) ∧
        ∀ x : Ici K,
          HasDerivWithinAt v
            (((Real.sqrt β*(x:ℝ)+value g x)^2-β)*value φ x+β*(value φ x)^3) (Ici K) (x:ℝ) ∧
          HasDerivWithinAt q (2*(Real.sqrt β*(x:ℝ)+value g x)*(value φ x)^2) (Ici K) (x:ℝ)) ∧
      Tendsto (value φ) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
      Tendsto (value g) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
      Tendsto (velocity g) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)) := by
  intro ha w dw G φ g Fs Fm
  have hG : ∀ x : Ici K, |G x| ≤ 2*(1+(x:ℝ)) := by
    intro x
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK).trans x.property
    have hs : Real.sqrt β ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,
      by simpa only [show (2:ℝ)^2=4 by norm_num] using hβ4⟩
    exact (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)).trans_le
      ((mul_le_mul_of_nonneg_right hs hx).trans (by linarith only [hx]))
  obtain ⟨As, Am, hAs, _hAm, hFs, hFm⟩ := halfLine_source_bounds hK hc
    (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])) (by norm_num)
    ((abs_of_pos hβ).trans_le hβ4) G hG φ g
  have hs := scalar_integral_iff_boundary (C := C) hK hc hp hcut hB hAs hβ hd hdp hdK hpos hdlim
    hratio hjet Fs.continuous.continuousOn (HalfLineGaussian.forcing_bound_extend ha _ hFs) φ
  have hm := magnetic_integral_iff_boundary hK hc hcut Fm.continuous.continuousOn
    (HalfLineGaussian.forcing_bound_extend ha _ hFm) g
  have hscalar : ∀ x : Ici K, (β*(x:ℝ)^2-β)*value φ x+Fs x =
      ((Real.sqrt β*(x:ℝ)+value g x)^2-β)*value φ x+β*(value φ x)^3 := by
    intro x
    dsimp only [Fs]
    rw [extend_coe, scalarSourceMap_apply]
    dsimp only [scalarSource, G, ContinuousMap.coe_mk]
    ring_nf
    rw [Real.sq_sqrt hβ.le]
    ring
  have hmagnetic : ∀ x : Ici K, Fm x =
      2*(Real.sqrt β*(x:ℝ)+value g x)*(value φ x)^2 := fun x => by
    dsimp only [Fm]
    rw [extend_coe, magneticSourceMap_apply]
    rfl
  constructor
  · intro hz
    obtain ⟨hKval, ⟨v, hv, hdv⟩, hφlim⟩ := hs.mp (fun x => (hz x).1)
    obtain ⟨⟨q, hq, hdq⟩, hglim, hgplim⟩ := hm.mp (fun x => (hz x).2)
    exact ⟨hKval, ⟨v, fun t => Real.sqrt β+q t,
      fun x => ⟨hv x, congrArg (Real.sqrt β+·) (hq x)⟩,
      fun x => ⟨(hdv x).congr_deriv (hscalar x), ((hdq x).const_add _).congr_deriv (hmagnetic x)⟩⟩,
      hφlim, hglim, hgplim⟩
  · rintro ⟨hKval, ⟨v, q, hvq, hdvq⟩, hφlim, hglim, hgplim⟩
    have hφ := hs.mpr ⟨hKval, ⟨v, fun x => (hvq x).1,
      fun x => ((hdvq x).1).congr_deriv (hscalar x).symm⟩, hφlim⟩
    have hg := hm.mpr ⟨⟨fun t => q t-Real.sqrt β,
      fun x => (congrArg (·-Real.sqrt β) (hvq x).2).trans (by ring),
      fun x => (((hdvq x).2).sub_const _).congr_deriv (hmagnetic x).symm⟩, hglim, hgplim⟩
    exact fun x => ⟨hφ x, hg x⟩

end GiantVortex.NonlinearLeft
end
