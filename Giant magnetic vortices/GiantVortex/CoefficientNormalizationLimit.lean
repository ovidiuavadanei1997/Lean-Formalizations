module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Continuity of the literal coefficient normalization at positive limiting
magnetic slope and nonzero limiting physical tail coefficient. -/

public section
open Real Filter
open scoped Topology
namespace GiantVortex.CoefficientNormalization

theorem tendsto_normalized_coefficient {ι : Type*} {l : Filter ι}
    {A b β C : ι → ℝ} {A₀ b₀ β₀ C₀ L : ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hb : Tendsto b l (𝓝 b₀))
    (hβ : Tendsto β l (𝓝 β₀)) (hC : Tendsto C l (𝓝 C₀))
    (hb₀ : 0 < b₀) (hC₀ : C₀ ≠ 0) (hL : 0 < L) :
    Tendsto (fun i => A i * (sqrt (b i))⁻¹ * exp (b i * L ^ 2 / 2) *
      L ^ (-β i / (2 * b i)) / C i) l
      (𝓝 (A₀ * (sqrt b₀)⁻¹ * exp (b₀ * L ^ 2 / 2) *
        L ^ (-β₀ / (2 * b₀)) / C₀)) := by
  have hs := ((continuous_sqrt.tendsto b₀).comp hb).inv₀ (sqrt_pos.mpr hb₀).ne'
  have he := (continuous_exp.tendsto _).comp (hb.mul_const (L ^ 2) |>.div_const 2)
  have hq := hβ.neg.div (hb.const_mul 2) (mul_pos (by norm_num) hb₀).ne'
  have hp : Tendsto (fun i => L ^ (-β i / (2 * b i))) l
      (𝓝 (L ^ (-β₀ / (2 * b₀)))) := by
    simpa only [rpow_def_of_pos hL, Function.comp_def, Pi.div_apply] using
      (continuous_exp.tendsto _).comp (hq.const_mul (log L))
  simpa only [Function.comp_def, Pi.div_def] using (((hA.mul hs).mul he).mul hp).div hC hC₀

end GiantVortex.CoefficientNormalization
end
