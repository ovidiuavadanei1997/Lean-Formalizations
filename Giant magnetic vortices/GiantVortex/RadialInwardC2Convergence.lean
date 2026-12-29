module

public import GiantVortex.RadialCanonicalC2Convergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Module.UniformConvergence
import Mathlib.Tactic.Linarith

/-! Convergence of actual inward jets, with the reflection sign (-1)^k.
The finite interval is fixed; the physical radius still tends to infinity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem reflected_jet_uniform_of_uniform {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (h : TendstoUniformlyOn (fun j => iteratedDeriv k (F j))
      (iteratedDeriv k f) l (Icc (-M) M)) :
    TendstoUniformlyOn (fun j => iteratedDeriv k (fun x => F j (-x)))
      (iteratedDeriv k (fun x => f (-x))) l (Icc L M) := by
  have hpre : TendstoUniformlyOn (fun j x => iteratedDeriv k (F j) (-x))
      (fun x => iteratedDeriv k f (-x)) l (Icc L M) := by
    refine (h.comp (fun x : ℝ => -x)).mono ?_
    intro x hx
    exact ⟨neg_le_neg hx.2, by linarith only [hL, hx.1, hx.2]⟩
  have hs := (uniformContinuous_const_smul ((-1 : ℝ) ^ k)).comp_tendstoUniformlyOn hpre
  change TendstoUniformlyOn (fun j x => iteratedDeriv k (fun y => F j (-y)) x)
    (fun x => iteratedDeriv k (fun y => f (-y)) x) l (Icc L M)
  simpa only [Function.comp_def, iteratedDeriv_comp_neg] using hs

theorem tendstoUniformlyOn_inward_canonical_jets
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    ∀ L : ℝ, 0 ≤ L → ∀ M : ℝ, ∀ k : ℕ, k ≤ 2 →
      TendstoUniformlyOn (fun j => iteratedDeriv k (Φ j))
        (iteratedDeriv k (fun η => (interfaceOrbit β).1 (-η))) atTop (Icc L M) ∧
      TendstoUniformlyOn (fun j => iteratedDeriv k (Γ j))
        (iteratedDeriv k (fun η => (interfaceOrbit β).2 (-η))) atTop (Icc L M) := by
  dsimp only
  intro L hL M k hk
  have h := tendstoUniformlyOn_canonical_jets J hJ βs hβJ β hβ n hn hninf U hU hmin M k hk
  have hφ := (Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 0).comp_tendstoUniformlyOn h
  have hΓ := (Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 1).comp_tendstoUniformlyOn h
  have hφ' := reflected_jet_uniform_of_uniform hL k hφ
  have hΓ' := reflected_jet_uniform_of_uniform hL k hΓ
  simpa only [sub_eq_add_neg] using And.intro hφ' hΓ'

end GiantVortex.RadialCompactness
end
