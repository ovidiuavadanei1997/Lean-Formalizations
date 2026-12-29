module

public import GiantVortex.FiniteLinearIVPBasics
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- Weak endpoint inequalities allow singleton pieces; every supplied
within derivative is still the actual derivative relative to its interval. -/
theorem concat_finite_paths_of_le
    (A : ℝ → (E →L[ℝ] E)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f g : ℝ → E)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t)
    (hg : ContinuousOn g (Icc b c))
    (hdg : ∀ t ∈ Icc b c, HasDerivWithinAt g (A t (g t)) (Icc b c) t)
    (heq : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Icc a c) ∧
      ∀ t ∈ Icc a c,
        HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
          (A t (if t ≤ b then f t else g t)) (Icc a c) t := by
  rcases eq_or_lt_of_le hab with hab | hab
  · subst a
    let W : ℝ → E := fun t => if t ≤ b then f t else g t
    have hWg : EqOn W g (Icc b c) := by
      intro t ht
      by_cases htb : t ≤ b
      · have htime : t = b := le_antisymm htb ht.1
        simpa only [W, htime, ite_eq_left le_rfl] using heq
      · exact ite_eq_right htb
    refine ⟨hg.congr hWg, ?_⟩
    intro t ht
    have hd := (hdg t ht).congr (fun s hs => hWg hs) (hWg ht)
    rw [← hWg ht] at hd
    exact hd
  · rcases eq_or_lt_of_le hbc with hbc | hbc
    · subst c
      let W : ℝ → E := fun t => if t ≤ b then f t else g t
      have hWf : EqOn W f (Icc a b) := fun _ ht => ite_eq_left ht.2
      refine ⟨hf.congr hWf, ?_⟩
      intro t ht
      have hd := (hdf t ht).congr (fun s hs => hWf hs) (hWf ht)
      rw [← hWf ht] at hd
      exact hd
    · exact concat_finite_paths A hab hbc f g hf hdf hg hdg heq

/-- Continuous linear coefficients produce an actual path on every finite
closed interval, with same-data uniqueness only on that interval. The
coefficient bound, time step, and finite cover are all constructed. -/
theorem exists_finite_linear_ivp
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A)
    (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (z₀ : E) :
    ∃ f : ℝ → E, f t₀ = z₀ ∧ ContinuousOn f (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t) ∧
      ∀ g : ℝ → E, g t₀ = z₀ → ContinuousOn g (Icc a b) →
        (∀ t ∈ Icc a b, HasDerivWithinAt g (A t (g t)) (Icc a b) t) →
          EqOn f g (Icc a b) := by
  obtain ⟨δ, hδ, _, hlocal⟩ := exists_uniform_local_linear_ivp A hA a b
  let L : ℕ → ℝ := fun n => max (t₀ - (n : ℝ) * δ) a
  let R : ℕ → ℝ := fun n => min (t₀ + (n : ℝ) * δ) b
  have hLa (n : ℕ) : a ≤ L n := le_max_right _ _
  have hLt (n : ℕ) : L n ≤ t₀ := by
    apply max_le
    · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hδ.le)
    · exact ht₀.1
  have htR (n : ℕ) : t₀ ≤ R n := by
    apply le_min
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.le)
    · exact ht₀.2
  have hRb (n : ℕ) : R n ≤ b := min_le_right _ _
  have hLL (n : ℕ) : L (n + 1) ≤ L n := by
    apply max_le_max_right
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hδ]
  have hRR (n : ℕ) : R n ≤ R (n + 1) := by
    apply min_le_min_right
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hδ]
  have hLstep (n : ℕ) : L n - δ ≤ L (n + 1) := by
    have h₁ : t₀ - ((n : ℝ) + 1) * δ ≤ L (n + 1) := by
      simpa only [L, Nat.cast_add, Nat.cast_one] using
        le_max_left (t₀ - ((n + 1 : ℕ) : ℝ) * δ) a
    have h₂ := hLa (n + 1)
    have hmax : L n ≤ L (n + 1) + δ := by
      apply max_le
      · linarith only [h₁]
      · linarith only [h₂, hδ]
    linarith only [hmax]
  have hRstep (n : ℕ) : R (n + 1) ≤ R n + δ := by
    have h₁ : R (n + 1) ≤ t₀ + ((n : ℝ) + 1) * δ := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using
        min_le_left (t₀ + ((n + 1 : ℕ) : ℝ) * δ) b
    have h₂ := hRb (n + 1)
    have hmin : R (n + 1) - δ ≤ R n := by
      apply le_min
      · linarith only [h₁]
      · linarith only [h₂, hδ]
    linarith only [hmin]
  have hexists : ∀ n : ℕ, ∃ f : ℝ → E, f t₀ = z₀ ∧
      ContinuousOn f (Icc (L n) (R n)) ∧
      ∀ t ∈ Icc (L n) (R n),
        HasDerivWithinAt f (A t (f t)) (Icc (L n) (R n)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨f, hf₀, hf, hdf⟩ := hlocal t₀ ht₀ z₀
      have hL₀ : L 0 = t₀ := by simp only [L, Nat.cast_zero, zero_mul, sub_zero,
        max_eq_left ht₀.1]
      have hR₀ : R 0 = t₀ := by simp only [R, Nat.cast_zero, zero_mul, add_zero,
        min_eq_left ht₀.2]
      have hsub : Icc (L 0) (R 0) ⊆ Icc (t₀ - δ) (t₀ + δ) := by
        intro t ht
        rw [hL₀, hR₀] at ht
        exact ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hδ]⟩
      exact ⟨f, hf₀, hf.mono hsub, fun t ht => (hdf t (hsub ht)).mono hsub⟩
    | succ n ih =>
      obtain ⟨f, hf₀, hf, hdf⟩ := ih
      obtain ⟨g, hg₀, hg, hdg⟩ := hlocal (L n)
        ⟨hLa n, (hLt n).trans ht₀.2⟩ (f (L n))
      have hsubL : Icc (L (n + 1)) (L n) ⊆ Icc (L n - δ) (L n + δ) := by
        intro t ht
        exact ⟨(hLstep n).trans ht.1, by linarith only [ht.2, hδ]⟩
      let v : ℝ → E := fun t => if t ≤ L n then g t else f t
      obtain ⟨hv, hdv⟩ := concat_finite_paths_of_le A (hLL n)
        ((hLt n).trans (htR n)) g f (hg.mono hsubL)
        (fun t ht => (hdg t (hsubL ht)).mono hsubL) hf hdf hg₀
      have hv₀ : v t₀ = z₀ := by
        calc
          v t₀ = f t₀ := by
            by_cases ht : t₀ ≤ L n
            · have htime : t₀ = L n := le_antisymm ht (hLt n)
              simp only [v, ite_eq_left ht]
              rw [htime]
              exact hg₀
            · exact ite_eq_right ht
          _ = z₀ := hf₀
      obtain ⟨w, hw₀, hw, hdw⟩ := hlocal (R n)
        ⟨ht₀.1.trans (htR n), hRb n⟩ (v (R n))
      have hsubR : Icc (R n) (R (n + 1)) ⊆ Icc (R n - δ) (R n + δ) := by
        intro t ht
        exact ⟨by linarith only [ht.1, hδ], ht.2.trans (hRstep n)⟩
      obtain ⟨hglue, hdglue⟩ := concat_finite_paths_of_le A
        ((hLt (n + 1)).trans (htR n)) (hRR n) v w hv hdv
        (hw.mono hsubR) (fun t ht => (hdw t (hsubR ht)).mono hsubR) hw₀.symm
      refine ⟨fun t => if t ≤ R n then v t else w t, ?_, hglue, hdglue⟩
      simpa only [ite_eq_left (htR n)] using hv₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNδ : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hLN : L N = a := by
    apply max_eq_right
    linarith only [hNδ, ht₀.2]
  have hRN : R N = b := by
    apply min_eq_right
    linarith only [hNδ, ht₀.1]
  obtain ⟨f, hf₀, hf, hdf⟩ := hexists N
  rw [hLN, hRN] at hf hdf
  refine ⟨f, hf₀, hf, hdf, ?_⟩
  intro g hg₀ hg hdg
  exact finite_path_unique A hA a b t₀ ht₀ f g hf hdf hg hdg (hf₀.trans hg₀.symm)

end GiantVortex.LinearIVP

end
