module

public import GiantVortex.RightTailCanonicalFamilies
public import GiantVortex.RightTailResponsePair
public import GiantVortex.RightTailModes
public import GiantVortex.RightTailSources

/-! The comparison norm, the two types of input, and directional
Fréchet derivatives for the two-parameter chart. -/

noncomputable section
public section
open Set GiantVortex.PairedHalfLineC2
open scoped BoundedContinuousFunction
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def weight (R K y : ℝ) := min ((1+y-K)/(R+K)) 1

@[expose] def sizeAt (u : ExteriorC2Space β K) (j : Fin 3) (y : Ici (K : ℝ)) :=
  Real.exp (Real.sqrt 2 * (y : ℝ)) * |fieldG u j y| +
    Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |fieldH u j y|

@[expose] def wNorm (R : ℝ) (u : ExteriorC2Space β K) :=
  ∑ j : Fin 3, ⨆ y : Ici (K : ℝ), sizeAt u j y / weight R K y

abbrev Forcing (K : Ioi (0 : ℝ)) :=
  (Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ)

@[expose] def scaled (ρ : ℝ) (S : ExteriorC2Space β K → Forcing K) : Prop :=
  ∀ u (y : Ici (K : ℝ)),
    let G := fieldG u 0 y
    let H := fieldH u 0 y
    (S u).1 y = Real.exp ((Real.sqrt 2 + ρ) * (y : ℝ)) * (-4 * G * H + 2 * G * H ^ 2) ∧
    (S u).2 y = Real.exp ((Real.sqrt (2 * (β : ℝ)) + ρ) * (y : ℝ)) *
      (-(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3))

@[expose] def basis (r : Option ℝ) (L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K) : Prop :=
  ∀ z (y : Ici (K : ℝ)),
    fieldG (L z) 0 y = z.1 * mode r (Real.sqrt 2) 1 y ∧
    fieldH (L z) 0 y = z.2 * mode r (Real.sqrt (2 * (β : ℝ))) 0 y

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def d1 (f : E → F) (x h : E) := fderiv ℝ f x h
@[expose] def d2 (f : E → F) (x h k : E) := d1 (fun t => d1 f t h) x k

end GiantVortex.RightTail
end
