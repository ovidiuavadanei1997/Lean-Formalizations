module

public import GiantVortex.RadialMinimizerSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! Smooth actual inward profiles, produced from full radial minimality. -/

public section
open Set
open scoped ContDiff
namespace GiantVortex.RadialFiniteWeber

theorem reflected_profiles_smooth_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (R : ℝ) :
    ContDiffOn ℝ ∞ (fun η : ℝ => U.1 (R - η)) (Iio R) ∧
      ContDiffOn ℝ ∞ (fun η : ℝ => (n : ℝ) / (R - η) * U.2 (R - η)) (Iio R) := by
  obtain ⟨hφ, ha⟩ := RadialVariation.smoothness_of_minimum hn hU hmin
  have hr : ContDiffOn ℝ ∞ (fun η : ℝ => R - η) (Iio R) := contDiffOn_const.sub contDiffOn_id
  have hm : MapsTo (fun η : ℝ => R - η) (Iio R) (Ioi (0 : ℝ)) := fun η hη => sub_pos.mpr hη
  have hΦ := hφ.comp hr hm
  have hA := ha.comp hr hm
  exact ⟨hΦ, (contDiffOn_const.div hr (fun η hη => (sub_pos.mpr hη).ne')).mul hA⟩

theorem reflected_profiles_contDiffOn_closed_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {L T R : ℝ} (hTR : T < R) :
    ContDiffOn ℝ 2 (fun η : ℝ => U.1 (R - η)) (Icc L T) ∧
      ContDiffOn ℝ 2 (fun η : ℝ => (n : ℝ) / (R - η) * U.2 (R - η)) (Icc L T) := by
  obtain ⟨hΦ, hΓ⟩ := reflected_profiles_smooth_of_minimum hn hU hmin R
  have hsub : Icc L T ⊆ Iio R := fun η hη => hη.2.trans_lt hTR
  exact ⟨(hΦ.mono hsub).of_le (by norm_num), (hΓ.mono hsub).of_le (by norm_num)⟩

theorem closed_jets_eq_deriv {f : ℝ → ℝ} {L T R : ℝ}
    (hLT : L < T) (hTR : T < R) (hf : ContDiffOn ℝ 2 f (Iio R)) :
    ∀ x ∈ Icc L T,
      derivWithin f (Icc L T) x = deriv f x ∧
      derivWithin (derivWithin f (Icc L T)) (Icc L T) x = deriv (deriv f) x := by
  have hs : UniqueDiffOn ℝ (Icc L T) := uniqueDiffOn_Icc hLT
  have hd : ∀ x ∈ Icc L T, DifferentiableAt ℝ f x := fun x hx => (hf.differentiableOn (by norm_num)).differentiableAt (Iio_mem_nhds (hx.2.trans_lt hTR))
  have hfirst : ∀ x ∈ Icc L T, derivWithin f (Icc L T) x = deriv f x := fun x hx => (hd x hx).derivWithin (hs x hx)
  have hfd : ContDiffOn ℝ 1 (deriv f) (Iio R) := hf.deriv_of_isOpen isOpen_Iio (by norm_num)
  intro x hx
  have hdd : DifferentiableAt ℝ (deriv f) x := hfd.differentiableOn_one.differentiableAt (Iio_mem_nhds (hx.2.trans_lt hTR))
  exact ⟨hfirst x hx, (derivWithin_congr hfirst (hfirst x hx)).trans (hdd.derivWithin (hs x hx))⟩

end GiantVortex.RadialFiniteWeber
end
