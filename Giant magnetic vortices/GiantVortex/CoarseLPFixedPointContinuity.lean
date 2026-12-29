module

public import GiantVortex.CoarseLPOperatorContinuity
public import GiantVortex.CoarseLPFixedPointState
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Joint continuity in the coefficient parameter AND arbitrary stable Cauchy
data of every actual coarse LP fixed-point family. The changing homogeneous
term is retained; no uniform distance between affine maps on an unbounded
space, no output-continuity hypothesis and no physical mode choice occurs. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLPFixedPointContinuity

local notation "E" => (Fin 4 → ℝ)
local notation "S" => (Fin 2 → ℝ)

/-- The actual scalar contraction bound produces the data-dependent norm
bound for EVERY family satisfying the raw fixed-point identity. -/
theorem norm_family_le {A : Type*} {Y : ℝ} (d : A → CoarseLP.Data Y)
    (F : A × S → (Ici Y →ᵇ E))
    (hB : ∀ a : A, CoarseLP.bound (d a) ≤ (1 / 2 : ℝ))
    (hFix : ∀ p : A × S,
      F p = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) (F p)) :
    ∀ p : A × S, ‖F p‖ ≤ 2 * ‖p.2‖ :=
  fun p => CoarseLP.norm_fixedPoint_le (d p.1) (hB p.1) p.2 (F p) (hFix p)

/-- The residual is at the other ACTUAL fixed point. The two changing
homogeneous terms remain, and only the first operator's contraction is used. -/
theorem norm_sub_family_le {A : Type*} {Y : ℝ} (d : A → CoarseLP.Data Y)
    (F : A × S → (Ici Y →ᵇ E))
    (hB : ∀ a : A, CoarseLP.bound (d a) ≤ (1 / 2 : ℝ))
    (hFix : ∀ p : A × S,
      F p = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) (F p))
    (p q : A × S) :
    ‖F p - F q‖ ≤ 2 *
      (‖CoarseLP.homogeneous (d p.1) p.2 - CoarseLP.homogeneous (d q.1) q.2‖ +
        ‖CoarseLP.linearPart (d p.1) - CoarseLP.linearPart (d q.1)‖ * ‖F q‖) :=
  LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
    (CoarseLP.linearPart (d p.1)) (CoarseLP.linearPart (d q.1))
    (CoarseLP.homogeneous (d p.1) p.2) (CoarseLP.homogeneous (d q.1) q.2)
    (F p) (F q) ((CoarseLP.norm_linearPart_le (d p.1)).trans (hB p.1)) (hFix p) (hFix q)

/-- Common actual coefficient/rate data and actual contraction smallness
force JOINT continuity of ANY raw family in parameter and unbounded stable
initial data. Both actual operator-norm continuities are produced internally. -/
theorem continuous_family {A : Type*} [MetricSpace A] {Y mStar μ γ C : ℝ}
    (d : A → CoarseLP.Data Y) (F : A × S → (Ici Y →ᵇ E))
    (hB : ∀ a : A, CoarseLP.bound (d a) ≤ (1 / 2 : ℝ))
    (hFix : ∀ p : A × S,
      F p = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) (F p))
    (hμ : 0 ≤ μ) (hμm : μ < mStar) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hμd : ∀ a : A, (d a).μ = μ) (hγd : ∀ a : A, (d a).γ = γ)
    (hCd : ∀ a : A, (d a).C = C)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ))) :
    Continuous F := by
  have hL := CoarseLPOperatorContinuity.continuous_linearPart d hμ hμm hγ hC
    hμd hγd hCd hmLower hm hR
  have hH := CoarseLPOperatorContinuity.continuous_homogeneous d hμm hμd hmLower hm
  have hJointH : Continuous (fun p : A × S => CoarseLP.homogeneous (d p.1) p.2) :=
    (hH.comp continuous_fst).clm_apply continuous_snd
  have hJointL : Continuous (fun p : A × S => CoarseLP.linearPart (d p.1)) :=
    hL.comp continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (Metric.tendsto_nhds (u := F) (a := F q)).mpr
  intro ε hε
  let Rhs : A × S → ℝ := fun p => 2 *
    (dist (CoarseLP.homogeneous (d p.1) p.2) (CoarseLP.homogeneous (d q.1) q.2) +
      dist (CoarseLP.linearPart (d p.1)) (CoarseLP.linearPart (d q.1)) * ‖F q‖)
  have hRhs : Continuous Rhs := by
    exact continuous_const.mul ((hJointH.dist continuous_const).add
      ((hJointL.dist continuous_const).mul continuous_const))
  have hlim : Tendsto Rhs (𝓝 q) (𝓝 0) := by
    simpa only [Rhs, dist_self, zero_mul, add_zero, mul_zero] using (hRhs.tendsto q)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with p hp
  change 2 *
    (dist (CoarseLP.homogeneous (d p.1) p.2) (CoarseLP.homogeneous (d q.1) q.2) +
      dist (CoarseLP.linearPart (d p.1)) (CoarseLP.linearPart (d q.1)) * ‖F q‖) < ε at hp
  rw [dist_eq_norm (CoarseLP.homogeneous (d p.1) p.2) (CoarseLP.homogeneous (d q.1) q.2),
    dist_eq_norm (CoarseLP.linearPart (d p.1)) (CoarseLP.linearPart (d q.1))] at hp
  rw [dist_eq_norm (F p) (F q)]
  exact (norm_sub_family_le d F hB hFix p q).trans_lt hp

/-- A genuine jointly continuous family is produced existentially by the
whole-space Banach theorem. Unrestricted raw fixed-point uniqueness is kept
separately from its norm and continuity conclusions. -/
theorem exists_continuous_family {A : Type*} [MetricSpace A] {Y mStar μ γ C : ℝ}
    (d : A → CoarseLP.Data Y)
    (hB : ∀ a : A, CoarseLP.bound (d a) ≤ (1 / 2 : ℝ))
    (hμ : 0 ≤ μ) (hμm : μ < mStar) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hμd : ∀ a : A, (d a).μ = μ) (hγd : ∀ a : A, (d a).γ = γ)
    (hCd : ∀ a : A, (d a).C = C)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ))) :
    ∃ F : A × S → (Ici Y →ᵇ E),
      (∀ p : A × S,
        F p = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) (F p)) ∧
      (∀ (p : A × S) (G : Ici Y →ᵇ E),
        G = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) G → G = F p) ∧
      (∀ p : A × S, ‖F p‖ ≤ 2 * ‖p.2‖) ∧ Continuous F := by
  classical
  choose F hFix hUnique using fun p : A × S =>
    CoarseLP.existsUnique_fixedPoint (d p.1) (hB p.1) p.2
  exact ⟨F, hFix, hUnique, norm_family_le d F hB hFix,
    continuous_family d F hB hFix hμ hμm hγ hC hμd hγd hCd hmLower hm hR⟩

end GiantVortex.CoarseLPFixedPointContinuity

end
