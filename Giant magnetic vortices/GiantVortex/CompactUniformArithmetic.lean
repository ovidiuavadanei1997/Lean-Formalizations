module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Tactic.Linarith

/-! Continuous real operations preserve uniform convergence on a compact
window with continuous limiting data. The approximating functions need not
be continuous outside that window or at the finitely many early indices. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.CompactUniformArithmetic

theorem comp_real {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {F : ι → X → ℝ} {g : ℝ → ℝ} {u : X → ℝ}
    (hs : IsCompact s) (hF : TendstoUniformlyOn F u l s)
    (hu : ContinuousOn u s) (hg : Continuous g) :
    TendstoUniformlyOn (fun i x => g (F i x)) (fun x => g (u x)) l s := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hu
  have huB (x : X) (hx : x ∈ s) : |u x| ≤ B := hB x hx
  have hlim : ∀ᶠ i in l, ∀ x ∈ s, F i x ∈ Icc (-B - 1) (B + 1) := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) 1 zero_lt_one] with i hi
    intro x hx
    have hd : |u x - F i x| < 1 := hi x hx
    have hu' := abs_le.mp (huB x hx)
    have hd' := abs_lt.mp hd
    exact ⟨by linarith only [hu'.1, hd'.2], by linarith only [hu'.2, hd'.1]⟩
  have htarget : ∀ x ∈ s, u x ∈ Icc (-B - 1) (B + 1) := by
    intro x hx
    have hu' := abs_le.mp (huB x hx)
    exact ⟨by linarith only [hu'.1], by linarith only [hu'.2]⟩
  have hc : UniformContinuousOn g (Icc (-B - 1) (B + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  exact hc.comp_tendstoUniformlyOn_eventually hlim htarget hF

theorem pow {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {F : ι → X → ℝ} {f : X → ℝ}
    (hs : IsCompact s) (hF : TendstoUniformlyOn F f l s)
    (hf : ContinuousOn f s) (k : ℕ) :
    TendstoUniformlyOn (fun i x => F i x ^ k) (fun x => f x ^ k) l s :=
  comp_real hs hF hf (continuous_id.pow k)

theorem mul {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {F G : ι → X → ℝ} {f g : X → ℝ}
    (hs : IsCompact s) (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    TendstoUniformlyOn (fun i x => F i x * G i x) (fun x => f x * g x) l s := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
    (hF.tendstoLocallyUniformlyOn.mul₀ hG.tendstoLocallyUniformlyOn hf hg)

theorem div {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {F G : ι → X → ℝ} {f g : X → ℝ}
    (hs : IsCompact s) (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hg0 : ∀ x ∈ s, g x ≠ 0) :
    TendstoUniformlyOn (fun i x => F i x / G i x) (fun x => f x / g x) l s := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
    (hF.tendstoLocallyUniformlyOn.div₀ hG.tendstoLocallyUniformlyOn hf hg hg0)

end GiantVortex.CompactUniformArithmetic
end
