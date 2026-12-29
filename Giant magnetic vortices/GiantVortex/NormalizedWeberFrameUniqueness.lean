module

public import GiantVortex.WeberNoncompactUniqueness

/-! Uniqueness of the normalized decaying model on its actual half-line.
Ambient representatives below K are deliberately not identified. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine

theorem normalized_weber_frames_eq {β K : ℝ} (hβ : 0 < β)
    {d dp e ep : ℝ → ℝ}
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x ∧
      HasDerivWithinAt dp ((β*x^2-β)*d x) (Ici K) x)
    (he : ∀ x ∈ Ici K, HasDerivWithinAt e (ep x) (Ici K) x ∧
      HasDerivWithinAt ep ((β*x^2-β)*e x) (Ici K) x)
    (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hdlim : Tendsto d atTop (𝓝 0)) (helim : Tendsto e atTop (𝓝 0))
    (hdK : d K = 1) (heK : e K = 1) :
    ∀ x ∈ Ici K, d x = e x ∧ dp x = ep x := by
  exact weber_forced_unique (F := fun _ => 0) hβ hd hpos hdlim
    (fun x hx => ⟨(hd x hx).1, by simpa only [add_zero] using (hd x hx).2⟩)
    (fun x hx => ⟨(he x hx).1, by simpa only [add_zero] using (he x hx).2⟩)
    (hdK.trans heK.symm) hdlim helim

end GiantVortex.ScalarHalfLine
end
