module

public import GiantVortex.FiniteLinearIVPContinuation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- A continuous real-time linear field has a unique actual whole-line
solution for every real initial time and initial state. No coefficient
bound on the whole line, nor any compatibility premise, is supplied. -/
theorem existsUnique_global_linear_ivp
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (t₀ : ℝ) (z₀ : E) :
    ∃! Z : ℝ → E, Z t₀ = z₀ ∧ ∀ t : ℝ, HasDerivAt Z (A t (Z t)) t := by
  classical
  let window : ℕ → Set ℝ := fun n =>
    Icc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1))
  have ht₀ (n : ℕ) : t₀ ∈ window n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor <;> linarith only [hn]
  have hfinite (n : ℕ) : ∃ f : ℝ → E, f t₀ = z₀ ∧
      ContinuousOn f (window n) ∧
      (∀ t ∈ window n, HasDerivWithinAt f (A t (f t)) (window n) t) ∧
      ∀ g : ℝ → E, g t₀ = z₀ → ContinuousOn g (window n) →
        (∀ t ∈ window n, HasDerivWithinAt g (A t (g t)) (window n) t) →
          EqOn f g (window n) :=
    exists_finite_linear_ivp A hA
      (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1)) t₀ (ht₀ n) z₀
  choose f hf using hfinite
  have hmono {n m : ℕ} (hnm : n ≤ m) : window n ⊆ window m := by
    have hnmR : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, hnmR]
  have hagree {n m : ℕ} (hnm : n ≤ m) : EqOn (f n) (f m) (window n) := by
    exact (hf n).2.2.2 (f m) (hf m).1 ((hf m).2.1.mono (hmono hnm))
      (fun t ht => ((hf m).2.2.1 t (hmono hnm ht)).mono (hmono hnm))
  have hcompat (n m : ℕ) (t : ℝ) (htn : t ∈ window n) (htm : t ∈ window m) :
      f n t = f m t := by
    exact (hagree (Nat.le_max_left n m) htn).trans
      (hagree (Nat.le_max_right n m) htm).symm
  have hexhaust (t : ℝ) : ∃ n : ℕ, |t - t₀| < (n : ℝ) + 1 := by
    obtain ⟨n, hn⟩ := exists_nat_gt |t - t₀|
    exact ⟨n, by linarith only [hn]⟩
  choose N hN using hexhaust
  have hinside (t : ℝ) :
      t ∈ Ioo (t₀ - ((N t : ℝ) + 1)) (t₀ + ((N t : ℝ) + 1)) := by
    have habs := abs_lt.mp (hN t)
    exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
  have hself (t : ℝ) : t ∈ window (N t) :=
    ⟨(hinside t).1.le, (hinside t).2.le⟩
  let Z : ℝ → E := fun t => f (N t) t
  have hZ₀ : Z t₀ = z₀ := (hf (N t₀)).1
  have hDZ (t : ℝ) : HasDerivAt Z (A t (Z t)) t := by
    have hnear : window (N t) ∈ 𝓝 t :=
      Icc_mem_nhds (hinside t).1 (hinside t).2
    have heq : Z =ᶠ[𝓝 t] f (N t) := by
      filter_upwards [hnear] with s hs
      exact hcompat (N s) (N t) s (hself s) hs
    exact (((hf (N t)).2.2.1 t (hself t)).hasDerivAt hnear).congr_of_eventuallyEq heq
  refine ⟨Z, ⟨hZ₀, hDZ⟩, ?_⟩
  intro Y hY
  funext t
  have hYcont : ContinuousOn Y (window (N t)) :=
    fun s _ => (hY.2 s).continuousAt.continuousWithinAt
  have hEq := (hf (N t)).2.2.2 Y hY.1 hYcont
    (fun s _ => (hY.2 s).hasDerivWithinAt)
  exact (hEq (hself t)).symm

end GiantVortex.LinearIVP

end
