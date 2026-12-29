module

public import GiantVortex.ActualScalarGaussianBoundsFrame

/-! Two representatives of the same normalized regular-origin mode have
identical physical value and derivative on their whole common half-open
interval. This allows quantitative estimates to be transported to retained
chart frames without changing any Gaussian rate. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarGaussianBounds

theorem normalized_regular_frames_eq (n : ℕ) (hn : 1 ≤ n) (β : ℝ) {K R : ℝ}
    (hR : R ≠ 0) (hKR : K < R)
    (D E Dm Em : C(Ico K R,ℝ)) (d dp dm dmp : ℝ → ℝ)
    (hv : ∀ x : Ico K R, d x = D x ∧ dp x = E x)
    (hvm : ∀ x : Ico K R, dm x = Dm x ∧ dmp x = Em x)
    (hd : ∀ x : Ico K R, HasDerivWithinAt d (dp x) (Ico K R) (x:ℝ) ∧
      HasDerivWithinAt dp
        ((((n:ℝ)/(R-x)-n*(R-x)/R^2)^2-β-1/(4*(R-x)^2))*D x) (Ico K R) (x:ℝ))
    (hdm : ∀ x : Ico K R, HasDerivWithinAt dm (dmp x) (Ico K R) (x:ℝ) ∧
      HasDerivWithinAt dmp
        ((((n:ℝ)/(R-x)-n*(R-x)/R^2)^2-β-1/(4*(R-x)^2))*Dm x) (Ico K R) (x:ℝ))
    (hlim : ∃ a : ℝ, Tendsto (fun x : Ico K R => D x/(R-x)^((n:ℝ)+1/2))
      (comap (fun x : Ico K R => (x:ℝ)) (𝓝[<] R)) (𝓝 a))
    (hlimm : ∃ a : ℝ, Tendsto (fun x : Ico K R => Dm x/(R-x)^((n:ℝ)+1/2))
      (comap (fun x : Ico K R => (x:ℝ)) (𝓝[<] R)) (𝓝 a))
    (hK : D ⟨K,le_rfl,hKR⟩ = 1) (hKm : Dm ⟨K,le_rfl,hKR⟩ = 1) :
    ∀ x : Ico K R, d x = dm x ∧ dp x = dmp x := by
  obtain ⟨a,ha⟩ := hlim
  obtain ⟨am,ham⟩ := hlimm
  have h1 := frame_eq_normalized n hn β hR hKR D E d dp hv
    (fun x => ⟨(hd x).1.congr_deriv (hv x).2,(hd x).2⟩) ha hK
  have h2 := frame_eq_normalized n hn β hR hKR Dm Em dm dmp hvm
    (fun x => ⟨(hdm x).1.congr_deriv (hvm x).2,(hdm x).2⟩) ham hKm
  exact fun x => ⟨(hv x).1.trans ((h1.1 x).trans ((h2.1 x).symm.trans (hvm x).1.symm)),
    (hv x).2.trans ((h1.2 x).trans ((h2.2 x).symm.trans (hvm x).2.symm))⟩

end GiantVortex.ActualScalarGaussianBounds
end
