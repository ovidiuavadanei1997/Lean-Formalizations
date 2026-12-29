module

public import GiantVortex.CoupledJostKernelBounds
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual convergent upper-tail translation and exact normalized kernel
representations of the existing coupled integral operator and velocity jet. -/

public section

open MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction

namespace GiantVortex.CoupledJostKernel

/-- Translation of a genuinely integrable half-line, with its actual integral. -/
theorem translate_integrableOn_Ici {g : ℝ → ℝ} (y : ℝ)
    (hg : IntegrableOn g (Ici y)) :
    IntegrableOn (fun t : ℝ => g (y + t)) (Ici 0) ∧
      (∫ t : ℝ in Ici 0, g (y + t)) = ∫ s : ℝ in Ici y, g s := by
  have hp : (fun t : ℝ => y + t) ⁻¹' Ici y = Ici 0 := by
    ext t
    simp
  have hm := measurePreserving_add_left (volume : Measure ℝ) y
  have he := measurableEmbedding_addLeft y
  refine ⟨?_, ?_⟩
  · have h := (hm.integrableOn_comp_preimage he).mpr hg
    simpa only [hp, Function.comp_def] using h
  · have h := hm.setIntegral_preimage_emb he g (Ici y)
    simpa only [hp] using h

/-- Real exponential tails are genuinely integrable at every real cutoff. -/
theorem integrableOn_exp_decay_Ici {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Ici T) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (a := -σ) (by linarith) T)

/-- Exact real exponential tail mass; this is not an assumed majorant value. -/
theorem integral_exp_decay_Ici {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    (∫ t : ℝ in Ici T, Real.exp (-σ * t)) = Real.exp (-σ * T) / σ := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -σ < 0)]
  simp

private theorem shifted_forcing_factor {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) (i : Fin 2) (t a : ℝ) :
    Real.exp (d.r i * (y : ℝ)) *
        (a * CoupledTailForcing.forcingAux Y d.r d.Q F i ((y : ℝ) + t)) =
      ∑ k : Fin 2,
        (a * Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * t) *
          d.Q i k (projIci Y ((y : ℝ) + t))) * F (projIci Y ((y : ℝ) + t)) k := by
  unfold CoupledTailForcing.forcingAux
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : Real.exp (d.r i * (y : ℝ)) * Real.exp (-d.r k * ((y : ℝ) + t)) =
      Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = a * (Real.exp (d.r i * (y : ℝ)) * Real.exp (-d.r k * ((y : ℝ) + t))) *
        d.Q i k (projIci Y ((y : ℝ) + t)) * F (projIci Y ((y : ℝ) + t)) k := by ring
    _ = _ := by rw [he]

/-- The existing actual coupled operator equals this translated integral.
The real realization uses the typed kernel only at nonnegative increments;
its integrability is produced, not an extra representation premise. -/
theorem operator_kernel_formula {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) (i : Fin 2) :
    let H : ℝ → ℝ := fun t => ∑ k : Fin 2,
      sinhKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k
    IntegrableOn H (Ici 0) ∧
      CoupledJostOperator.operator d F y i = ∫ t : ℝ in Ici 0, H t := by
  let H : ℝ → ℝ := fun t => ∑ k : Fin 2,
    sinhKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k
  let g : ℝ → ℝ := fun s => Real.exp (d.r i * (y : ℝ)) *
    (Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
      CoupledTailForcing.forcingAux Y d.r d.Q F i s)
  have hg : IntegrableOn g (Ici (y : ℝ)) :=
    (CoupledJostOperator.integrableOn_integrand d F y i).const_mul _
  have hT := translate_integrableOn_Ici (y : ℝ) hg
  have hEq : ∀ t ∈ Ici (0 : ℝ), g ((y : ℝ) + t) = H t := by
    intro t ht
    have hsy : Y ≤ (y : ℝ) + t := le_trans y.property (le_add_of_nonneg_right ht)
    have hproj0 : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) :=
      projIci_of_mem (a := 0) (x := t) ht
    have hprojY : projIci Y ((y : ℝ) + t) = (⟨(y : ℝ) + t, hsy⟩ : Ici Y) :=
      projIci_of_mem (a := Y) (x := (y : ℝ) + t) hsy
    have h := shifted_forcing_factor d F y i t (Real.sinh (d.m i * t) / d.m i)
    dsimp only [g, H]
    rw [add_sub_cancel_left, hproj0]
    simp_rw [sinhKernel_apply]
    rw [hprojY] at h ⊢
    exact h
  have hOp : CoupledJostOperator.operator d F y i = ∫ s : ℝ in Ici (y : ℝ), g s := by
    rw [CoupledJostOperator.operator_apply]
    dsimp only [g]
    rw [integral_const_mul]
  refine ⟨hT.1.congr_fun hEq measurableSet_Ici, ?_⟩
  rw [hOp, ← hT.2]
  exact setIntegral_congr_fun measurableSet_Ici hEq

/-- The actual velocity response has the translated cosh kernel, with its
own convergence proof from the genuine forcing bound. No derivative identity
or supplied integral representation is an input. -/
theorem velocity_kernel_formula {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) (i : Fin 2) :
    let H : ℝ → ℝ := fun t => ∑ k : Fin 2,
      coshKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k
    IntegrableOn H (Ici 0) ∧
      Real.exp (d.r i * (y : ℝ)) *
        (-(∫ s : ℝ in Ici (y : ℝ), Real.cosh (d.m i * (s - (y : ℝ))) *
          CoupledTailForcing.forcingAux Y d.r d.Q F i s)) =
        -(∫ t : ℝ in Ici 0, H t) := by
  let H : ℝ → ℝ := fun t => ∑ k : Fin 2,
    coshKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k
  let g : ℝ → ℝ := fun s => Real.exp (d.r i * (y : ℝ)) *
    (Real.cosh (d.m i * (s - (y : ℝ))) *
      CoupledTailForcing.forcingAux Y d.r d.Q F i s)
  have hBase : IntegrableOn (fun s : ℝ => Real.cosh (d.m i * (s - (y : ℝ))) *
      CoupledTailForcing.forcingAux Y d.r d.Q F i s) (Ici (y : ℝ)) := by
    apply RightGreen.integrableOn_cosh_mul_of_bound
      (p := d.r i + d.σ) (M := d.M * ‖F‖)
      (d.rate_pos i) (by linarith [d.weight_ge i, d.gain_pos])
      (mul_nonneg d.M_nonneg (norm_nonneg F))
    · exact (CoupledTailForcing.continuous_forcingAux Y d.r d.Q F i).aestronglyMeasurable
    · intro s hs
      exact CoupledTailForcing.abs_forcingAux_le d.row_bound F i s (le_trans y.property hs)
  have hg : IntegrableOn g (Ici (y : ℝ)) := hBase.const_mul _
  have hT := translate_integrableOn_Ici (y : ℝ) hg
  have hEq : ∀ t ∈ Ici (0 : ℝ), g ((y : ℝ) + t) = H t := by
    intro t ht
    have hsy : Y ≤ (y : ℝ) + t := le_trans y.property (le_add_of_nonneg_right ht)
    have hproj0 : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) :=
      projIci_of_mem (a := 0) (x := t) ht
    have hprojY : projIci Y ((y : ℝ) + t) = (⟨(y : ℝ) + t, hsy⟩ : Ici Y) :=
      projIci_of_mem (a := Y) (x := (y : ℝ) + t) hsy
    have h := shifted_forcing_factor d F y i t (Real.cosh (d.m i * t))
    dsimp only [g, H]
    rw [add_sub_cancel_left, hproj0]
    simp_rw [coshKernel_apply]
    rw [hprojY] at h ⊢
    exact h
  refine ⟨hT.1.congr_fun hEq measurableSet_Ici, ?_⟩
  have he : (∫ s : ℝ in Ici (y : ℝ), g s) = ∫ t : ℝ in Ici 0, H t := by
    rw [← hT.2]
    exact setIntegral_congr_fun measurableSet_Ici hEq
  calc
    _ = -(∫ s : ℝ in Ici (y : ℝ), g s) := by
      dsimp only [g]
      rw [integral_const_mul]
      ring
    _ = _ := by rw [he]

end GiantVortex.CoupledJostKernel

end
