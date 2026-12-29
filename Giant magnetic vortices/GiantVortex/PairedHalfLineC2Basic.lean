module

public import GiantVortex.HalfLineWeightedJetBasic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Paired weighted second jets on a closed half-line. The pointwise pair is
inside each supremum, and the three derivative orders carry the sum norm. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.PairedHalfLineC2

/-- Three bounded continuous paired coordinates, with the sum norm over orders. -/
@[reducible, expose] def Ambient (a : ℝ) :=
  PiLp 1 (fun _ : Fin 3 => (Ici a →ᵇ WithLp 1 (ℝ × ℝ)))

/-- The first normalized component of one derivative order. -/
@[expose] def projectG (a : ℝ) (j : Fin 3) : Ambient a →L[ℝ] (Ici a →ᵇ ℝ) :=
  ((WithLp.fstL 1 ℝ ℝ ℝ).compLeftContinuousBounded (Ici a)).comp
    (PiLp.proj 1 (fun _ : Fin 3 => (Ici a →ᵇ WithLp 1 (ℝ × ℝ))) j)

/-- The second normalized component of one derivative order. -/
@[expose] def projectH (a : ℝ) (j : Fin 3) : Ambient a →L[ℝ] (Ici a →ᵇ ℝ) :=
  ((WithLp.sndL 1 ℝ ℝ ℝ).compLeftContinuousBounded (Ici a)).comp
    (PiLp.proj 1 (fun _ : Fin 3 => (Ici a →ᵇ WithLp 1 (ℝ × ℝ))) j)

/-- Adjacent normalized first-component orders as a weighted C¹ pair. -/
@[expose] def adjacentG (a : ℝ) (j : Fin 2) : Ambient a →L[ℝ] HalfLineC1.Pair a :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ (Ici a →ᵇ ℝ) (Ici a →ᵇ ℝ)).symm.toContinuousLinearMap.comp
    ((projectG a j.castSucc).prod (projectG a j.succ))

/-- Adjacent normalized second-component orders as a weighted C¹ pair. -/
@[expose] def adjacentH (a : ℝ) (j : Fin 2) : Ambient a →L[ℝ] HalfLineC1.Pair a :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ (Ici a →ᵇ ℝ) (Ici a →ᵇ ℝ)).symm.toContinuousLinearMap.comp
    ((projectH a j.castSucc).prod (projectH a j.succ))

/-- Four genuine adjacent derivative constraints, with physical coordinates
obtained by multiplying normalized coordinates by the continuous weights. -/
@[expose] def jetSubmodule (a : ℝ) (wG wH : C(Ici a, ℝ)) : Submodule ℝ (Ambient a) :=
  (⨅ j : Fin 2, (HalfLineC1.jetSubmodule a wG wG).comap (adjacentG a j).toLinearMap) ⊓
    (⨅ j : Fin 2, (HalfLineC1.jetSubmodule a wH wH).comap (adjacentH a j).toLinearMap)

/-- Compatible paired weighted second jets. -/
@[reducible, expose] def Jet (a : ℝ) (wG wH : C(Ici a, ℝ)) := jetSubmodule a wG wH

theorem mem_jetSubmodule {a : ℝ} {wG wH : C(Ici a, ℝ)} {z : Ambient a} :
    z ∈ jetSubmodule a wG wH ↔
      (∀ j : Fin 2, adjacentG a j z ∈ HalfLineC1.jetSubmodule a wG wG) ∧
      (∀ j : Fin 2, adjacentH a j z ∈ HalfLineC1.jetSubmodule a wH wH) := by
  simp only [jetSubmodule, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

/-- The physical first-component derivative of order `j`. -/
@[expose] def fieldG {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) : C(Ici a, ℝ) :=
  wG * (projectG a j z.val).toContinuousMap

/-- The physical second-component derivative of order `j`. -/
@[expose] def fieldH {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) : C(Ici a, ℝ) :=
  wH * (projectH a j z.val).toContinuousMap

theorem projectG_apply {a : ℝ} (j : Fin 3) (z : Ambient a) (x : Ici a) :
    projectG a j z x = (z j x).fst := rfl

theorem projectH_apply {a : ℝ} (j : Fin 3) (z : Ambient a) (x : Ici a) :
    projectH a j z x = (z j x).snd := rfl

theorem fieldG_apply {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) :
    fieldG z j x = wG x * (z.val j x).fst := rfl

theorem fieldH_apply {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) :
    fieldH z j x = wH x * (z.val j x).snd := rfl

/-- Genuine first-component adjacent within derivatives, including the cutoff. -/
theorem hasDerivWithinAt_fieldG {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 2) (x : Ici a) :
    HasDerivWithinAt (HalfLineC1.extend (fieldG z j.castSucc))
      (fieldG z j.succ x) (Ici a) (x : ℝ) := by
  exact HalfLineC1.hasDerivWithinAt_extend_of_mem ((mem_jetSubmodule.mp z.property).1 j) x

/-- Genuine second-component adjacent within derivatives, including the cutoff. -/
theorem hasDerivWithinAt_fieldH {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 2) (x : Ici a) :
    HasDerivWithinAt (HalfLineC1.extend (fieldH z j.castSucc))
      (fieldH z j.succ x) (Ici a) (x : ℝ) := by
  exact HalfLineC1.hasDerivWithinAt_extend_of_mem ((mem_jetSubmodule.mp z.property).2 j) x

end GiantVortex.PairedHalfLineC2
end
