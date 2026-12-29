module

public import GiantVortex.RadialInwardC2Convergence
public import GiantVortex.RadialTrueOverlapJets
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.NormNum

/-! Transfer of the actual magnetic C² limit to the closed-window jets
used by the finite symbol calculus, including both endpoints. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem closed_jet_convergence {R : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {L M : ℝ}
    (hLM : L < M) (hR : Tendsto R atTop atTop)
    (hG : ∀ j, ContDiffOn ℝ 2 (G j) (Iio (R j))) (hg : ContDiff ℝ 2 g)
    (hfirst : TendstoUniformlyOn (fun j => deriv (G j)) (deriv g) atTop (Icc L M))
    (hsecond : TendstoUniformlyOn (fun j => deriv (deriv (G j))) (deriv (deriv g)) atTop (Icc L M)) :
    TendstoUniformlyOn (fun j => derivWithin (G j) (Icc L M))
      (derivWithin g (Icc L M)) atTop (Icc L M) ∧
    TendstoUniformlyOn (fun j => derivWithin (derivWithin (G j) (Icc L M)) (Icc L M))
      (derivWithin (derivWithin g (Icc L M)) (Icc L M)) atTop (Icc L M) := by
  have hlim := RadialTrueOverlap.closed_jets_eq_deriv_of_germs hLM (fun x _ => hg.contDiffAt (x := x))
  have hfin : ∀ᶠ j in atTop, ∀ x ∈ Icc L M,
      derivWithin (G j) (Icc L M) x = deriv (G j) x ∧
      derivWithin (derivWithin (G j) (Icc L M)) (Icc L M) x = deriv (deriv (G j)) x := by
    filter_upwards [hR.eventually (eventually_gt_atTop M)] with j hj
    exact closed_jets_eq_deriv hLM hj (hG j)
  exact ⟨(hfirst.congr (hfin.mono fun j hj x hx => (hj x hx).1.symm)).congr_right
      (fun x hx => (hlim x hx).1.symm),
    (hsecond.congr (hfin.mono fun j hj x hx => (hj x hx).2.symm)).congr_right
      (fun x hx => (hlim x hx).2.symm)⟩

theorem tendstoUniformlyOn_closed_magnetic_jets
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let g : ℝ → ℝ := fun η => (interfaceOrbit β).2 (-η)
    ∀ L : ℝ, 0 ≤ L → ∀ M : ℝ, L < M →
      TendstoUniformlyOn (fun j => derivWithin (Γ j) (Icc L M))
        (derivWithin g (Icc L M)) atTop (Icc L M) ∧
      TendstoUniformlyOn (fun j => derivWithin (derivWithin (Γ j) (Icc L M)) (Icc L M))
        (derivWithin (derivWithin g (Icc L M)) (Icc L M)) atTop (Icc L M) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
  dsimp only
  intro L hL M hLM
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  have hΓ (j : ℕ) : ContDiffOn ℝ 2 (Γ j) (Iio (R j)) :=
    ((reflected_profiles_smooth_of_minimum ((Nat.le_succ 1).trans (hn j))
      (hU j) (hmin j) (R j)).2).of_le (by norm_num)
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hfirst := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L hL M 1 (by norm_num)).2
  have hsecond := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L hL M 2 (by norm_num)).2
  apply closed_jet_convergence (g := fun η => (interfaceOrbit β).2 (-η))
    hLM hRinf hΓ (hc.2.1.comp contDiff_id.neg)
  · simpa only [iteratedDeriv_one] using hfirst
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsecond

end GiantVortex.RadialFiniteWeber
end
