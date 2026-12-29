module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual two-channel forcing on a typed closed ray and its explicit clamp
realization. The weighted row estimate implies the forcing envelope; it is
never replaced by an assumed forcing or integral/operator bound. -/

public section

open Set
open scoped BigOperators BoundedContinuousFunction

namespace GiantVortex.CoupledTailForcing

/-- Literal forcing at a genuine source-ray point. No positivity of rates is
needed for this finite algebraic expression. -/
@[expose] noncomputable def forcing (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (i : Fin 2) (s : Ici Y) : ℝ :=
  ∑ k : Fin 2, Q i k s * Real.exp (-r k * (s : ℝ)) * F s k

/-- Explicit auxiliary real realization. All convolution regions later lie
inside the ray, where the following theorem proves exact agreement. -/
@[expose] noncomputable def forcingAux (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (i : Fin 2) (s : ℝ) : ℝ :=
  ∑ k : Fin 2, Q i k (projIci Y s) * Real.exp (-r k * s) * F (projIci Y s) k

/-- Complete agreement of the explicit real realization on the source ray. -/
theorem forcingAux_eq (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (i : Fin 2) (s : ℝ) (hs : Y ≤ s) :
    forcingAux Y r Q F i s = forcing Y r Q F i ⟨s, hs⟩ := by
  have he : projIci Y s = (⟨s, hs⟩ : Ici Y) :=
    projIci_of_mem (a := Y) (x := s) hs
  simp only [forcingAux, forcing, he]

private theorem continuous_retraction (Y : ℝ) : Continuous (projIci Y : ℝ → Ici Y) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left Y s)

/-- The typed forcing is genuinely continuous for every bounded-continuous
input and actual continuous coefficient matrix. -/
theorem continuous_forcing (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) :
    Continuous (forcing Y r Q F i) := by
  unfold forcing
  apply continuous_finsetSum
  intro k _
  exact (((Q i k).continuous).mul
    (((continuous_const.mul continuous_subtype_val) :
      Continuous (fun s : Ici Y => -r k * (s : ℝ))).rexp)).mul
    ((continuous_apply k).comp F.continuous)

/-- The auxiliary realization is continuous by its actual retraction formula;
this does not impose any coefficient data outside the source ray. -/
theorem continuous_forcingAux (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) :
    Continuous (forcingAux Y r Q F i) := by
  unfold forcingAux
  apply continuous_finsetSum
  intro k _
  exact (((Q i k).continuous.comp (continuous_retraction Y)).mul
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (-r k * s)))).mul
    (((continuous_apply k).comp F.continuous).comp (continuous_retraction Y))

/-- Pullback and the finite forcing formula preserve actual addition. -/
theorem forcingAux_add (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (F G : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) :
    forcingAux Y r Q (F + G) i =
      fun s => forcingAux Y r Q F i s + forcingAux Y r Q G i s := by
  funext s
  simp only [forcingAux, BoundedContinuousFunction.add_apply, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

/-- The explicit forcing formula is real-linear, including negative scalars. -/
theorem forcingAux_smul (Y : ℝ) (r : Fin 2 → ℝ)
    (Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)) (a : ℝ)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) :
    forcingAux Y r Q (a • F) i = fun s => a * forcingAux Y r Q F i s := by
  funext s
  simp only [forcingAux, BoundedContinuousFunction.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual weighted row bound produces the complete forcing envelope.
This purely algebraic lemma needs no sign condition on the rates or sigma. -/
theorem abs_forcing_le {Y σ M : ℝ} {r : Fin 2 → ℝ}
    {Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)}
    (hRow : ∀ (i : Fin 2) (s : Ici Y),
      (∑ k : Fin 2, |Q i k s| * Real.exp ((r i - r k) * (s : ℝ))) ≤
        M * Real.exp (-σ * (s : ℝ)))
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) (s : Ici Y) :
    |forcing Y r Q F i s| ≤ M * ‖F‖ * Real.exp (-(r i + σ) * (s : ℝ)) := by
  have hF (k : Fin 2) : |F s k| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (F s) k).trans (F.norm_coe_le_norm s)
  unfold forcing
  calc
    |∑ k : Fin 2, Q i k s * Real.exp (-r k * (s : ℝ)) * F s k| ≤
        ∑ k : Fin 2, |Q i k s * Real.exp (-r k * (s : ℝ)) * F s k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 2, |Q i k s| * Real.exp (-r k * (s : ℝ)) * |F s k| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑ k : Fin 2, |Q i k s| * Real.exp (-r k * (s : ℝ)) * ‖F‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hF k)
        (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = (‖F‖ * Real.exp (-r i * (s : ℝ))) *
        (∑ k : Fin 2, |Q i k s| * Real.exp ((r i - r k) * (s : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have he : Real.exp (-r i * (s : ℝ)) * Real.exp ((r i - r k) * (s : ℝ)) =
          Real.exp (-r k * (s : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        |Q i k s| * Real.exp (-r k * (s : ℝ)) * ‖F‖ =
            ‖F‖ * |Q i k s| *
              (Real.exp (-r i * (s : ℝ)) * Real.exp ((r i - r k) * (s : ℝ))) := by
          rw [he]
          ring
        _ = _ := by ring
    _ ≤ (‖F‖ * Real.exp (-r i * (s : ℝ))) * (M * Real.exp (-σ * (s : ℝ))) :=
      mul_le_mul_of_nonneg_left (hRow i s)
        (mul_nonneg (norm_nonneg F) (Real.exp_pos _).le)
    _ = M * ‖F‖ * Real.exp (-(r i + σ) * (s : ℝ)) := by
      have he : Real.exp (-r i * (s : ℝ)) * Real.exp (-σ * (s : ℝ)) =
          Real.exp (-(r i + σ) * (s : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = M * ‖F‖ * (Real.exp (-r i * (s : ℝ)) * Real.exp (-σ * (s : ℝ))) := by ring
        _ = _ := by rw [he]

/-- Every actual real integration point on the ray has the same produced
forcing envelope; no value below Y is constrained. -/
theorem abs_forcingAux_le {Y σ M : ℝ} {r : Fin 2 → ℝ}
    {Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)}
    (hRow : ∀ (i : Fin 2) (s : Ici Y),
      (∑ k : Fin 2, |Q i k s| * Real.exp ((r i - r k) * (s : ℝ))) ≤
        M * Real.exp (-σ * (s : ℝ)))
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (i : Fin 2) (s : ℝ) (hs : Y ≤ s) :
    |forcingAux Y r Q F i s| ≤ M * ‖F‖ * Real.exp (-(r i + σ) * s) := by
  rw [forcingAux_eq Y r Q F i s hs]
  exact abs_forcing_le hRow F i ⟨s, hs⟩

end GiantVortex.CoupledTailForcing

end
