module

public import GiantVortex.CompactUniformArithmetic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Uniform convergence of the literal Weber symbol formulas. These are
generic algebraic consumers; actual radial jets and curvature limits are
supplied separately from the minimizer equations. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.WeberSymbolConvergence

theorem momentum {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {G A : ι → X → ℝ} {g : X → ℝ} {βn : ι → ℝ} {β : ℝ}
    (hs : IsCompact s) (hG : TendstoUniformlyOn G g l s) (hg : ContinuousOn g s)
    (hβ : Tendsto βn l (𝓝 β)) (hA : TendstoUniformlyOn A (fun _ => 0) l s) :
    TendstoUniformlyOn (fun j x => Real.sqrt (G j x ^ 2 - βn j - A j x))
      (fun x => Real.sqrt (g x ^ 2 - β)) l s := by
  have hrad : TendstoUniformlyOn (fun j x => G j x ^ 2 - βn j - A j x)
      (fun x => g x ^ 2 - β - 0) l s :=
    ((CompactUniformArithmetic.pow hs hG hg 2).sub hβ.tendstoUniformly_const.tendstoUniformlyOn).sub hA
  have hrad' : TendstoUniformlyOn (fun j x => G j x ^ 2 - βn j - A j x)
      (fun x => g x ^ 2 - β) l s := by simpa only [sub_zero] using hrad
  exact CompactUniformArithmetic.comp_real hs hrad' ((hg.pow 2).sub continuousOn_const)
    Real.continuous_sqrt

theorem first_jet {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {G G₁ P B : ι → X → ℝ} {g g₁ p : X → ℝ}
    (hs : IsCompact s) (hG : TendstoUniformlyOn G g l s)
    (hG₁ : TendstoUniformlyOn G₁ g₁ l s) (hP : TendstoUniformlyOn P p l s)
    (hB : TendstoUniformlyOn B (fun _ => 0) l s)
    (hg : ContinuousOn g s) (hg₁ : ContinuousOn g₁ s) (hp : ContinuousOn p s)
    (hp0 : ∀ x ∈ s, p x ≠ 0) :
    TendstoUniformlyOn (fun j x => (G j x * G₁ j x - B j x) / P j x)
      (fun x => g x * g₁ x / p x) l s := by
  have hn : TendstoUniformlyOn (fun j x => G j x * G₁ j x - B j x)
      (fun x => g x * g₁ x - 0) l s :=
    (CompactUniformArithmetic.mul hs hG hG₁ hg hg₁).sub hB
  have hn' : TendstoUniformlyOn (fun j x => G j x * G₁ j x - B j x)
      (fun x => g x * g₁ x) l s := by simpa only [sub_zero] using hn
  exact CompactUniformArithmetic.div hs hn' hP (hg.mul hg₁) hp hp0

theorem second_jet {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {G G₁ G₂ P P₁ C : ι → X → ℝ} {g g₁ g₂ p p₁ : X → ℝ}
    (hs : IsCompact s) (hG : TendstoUniformlyOn G g l s)
    (hG₁ : TendstoUniformlyOn G₁ g₁ l s) (hG₂ : TendstoUniformlyOn G₂ g₂ l s)
    (hP : TendstoUniformlyOn P p l s) (hP₁ : TendstoUniformlyOn P₁ p₁ l s)
    (hC : TendstoUniformlyOn C (fun _ => 0) l s)
    (hg : ContinuousOn g s) (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s)
    (hp : ContinuousOn p s) (hp₁ : ContinuousOn p₁ s) (hp0 : ∀ x ∈ s, p x ≠ 0) :
    TendstoUniformlyOn
      (fun j x => (G₁ j x ^ 2 + G j x * G₂ j x - C j x - P₁ j x ^ 2) / P j x)
      (fun x => (g₁ x ^ 2 + g x * g₂ x - p₁ x ^ 2) / p x) l s := by
  have hn : TendstoUniformlyOn
      (fun j x => G₁ j x ^ 2 + G j x * G₂ j x - C j x - P₁ j x ^ 2)
      (fun x => g₁ x ^ 2 + g x * g₂ x - 0 - p₁ x ^ 2) l s :=
    (((CompactUniformArithmetic.pow hs hG₁ hg₁ 2).add
      (CompactUniformArithmetic.mul hs hG hG₂ hg hg₂)).sub hC).sub
        (CompactUniformArithmetic.pow hs hP₁ hp₁ 2)
  have hn' : TendstoUniformlyOn
      (fun j x => G₁ j x ^ 2 + G j x * G₂ j x - C j x - P₁ j x ^ 2)
      (fun x => g₁ x ^ 2 + g x * g₂ x - p₁ x ^ 2) l s := by
    simpa only [sub_zero] using hn
  exact CompactUniformArithmetic.div hs hn' hP
    (((hg₁.pow 2).add (hg.mul hg₂)).sub (hp₁.pow 2)) hp hp0

end GiantVortex.WeberSymbolConvergence
end
