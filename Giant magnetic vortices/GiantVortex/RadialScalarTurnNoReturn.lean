module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! Ordinary finite-interval first-turn infrastructure for the radial scalar
ODE. This finite-interval proof follows Proposition 2.1's decreasing-Q/no-return
argument. It does not assert a manuscript theorem or a minimizer conclusion. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialScalarTurn

/-- A negative scalar derivative cannot return to zero after entering a
nonpositive-Q region while the magnetic coefficient is nonincreasing. -/
theorem deriv_neg_on_Icc_of_nonpos_turn
    {φ g : ℝ → ℝ} {β a b : ℝ}
    (ha : 0 < a)
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hφ0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r)
    (hβ : 0 ≤ β) (hg : AntitoneOn g (Ioi 0))
    (heq : ∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv φ) r + r⁻¹ * deriv φ r =
        (g r + β * (φ r ^ 2 - 1)) * φ r)
    (hneg : deriv φ a < 0)
    (hQ : g a + β * (φ a ^ 2 - 1) ≤ 0) :
    ∀ r ∈ Icc a b, deriv φ r < 0 := by
  have hφ' : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  intro r hr
  by_contra h
  have hseg : Icc a r ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_le hx.1
  have hroot : (0 : ℝ) ∈ deriv φ '' Icc a r := intermediate_value_Icc hr.1 (hφ'.continuousOn.mono hseg) ⟨hneg.le, le_of_not_gt h⟩
  let Z : Set ℝ := Icc a r ∩ (deriv φ) ⁻¹' {0}
  have hZclosed : IsClosed Z := (hφ'.continuousOn.mono hseg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  rcases hroot with ⟨x0, hx0, hxzero⟩
  have hZne : Z.Nonempty := ⟨x0, hx0, hxzero⟩
  obtain ⟨c, hc, hmin⟩ := hZcompact.exists_isMinOn hZne continuousOn_id
  have hczero : deriv φ c = 0 := hc.2
  have hnonpos : ∀ t ∈ Icc a c, deriv φ t ≤ 0 :=
    fun t ht => le_of_not_gt fun hpos =>
      let hsub : Icc a t ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_le hx.1
      let hz := intermediate_value_Icc ht.1 (hφ'.continuousOn.mono hsub) ⟨hneg.le, hpos.le⟩
      hz.elim fun z hz =>
        let hzZ : z ∈ Z := ⟨⟨hz.1.1, hz.1.2.trans (ht.2.trans hc.1.2)⟩, hz.2⟩
        let hcz : c ≤ z := hmin hzZ
        let heqzt : z = t := le_antisymm hz.1.2 (ht.2.trans hcz)
        hpos.ne' (heqzt ▸ hz.2)
  have hsubac : Icc a c ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_le hx.1
  have hφanti : AntitoneOn φ (Icc a c) := antitoneOn_of_deriv_nonpos (convex_Icc a c)
    (hφ.continuousOn.mono hsubac)
    ((hφ.differentiableOn (by norm_num)).mono (interior_subset.trans hsubac))
    (fun x hx => hnonpos x (interior_subset hx))
  have hq : ∀ x ∈ Icc a c, g x + β * (φ x ^ 2 - 1) ≤ 0 :=
    fun x hx => (add_le_add (hg ha (hsubac hx) hx.1)
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((sq_le_sq₀ (hφ0 x (hsubac hx)) (hφ0 a ha)).mpr
          (hφanti ⟨le_rfl, hc.1.1⟩ hx hx.1)) 1) hβ)).trans hQ
  have hpD : ∀ x ∈ Icc a c, HasDerivAt (fun t => t * deriv φ t)
      (deriv φ x + x * deriv (deriv φ) x) x :=
    fun x hx => by
      simpa only [one_mul, id_eq, Pi.mul_apply] using (hasDerivAt_id x).fun_mul
        ((hφ'.differentiableOn_one x (hsubac hx)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsubac hx))).hasDerivAt
  have hflux : ∀ x ∈ Icc a c, deriv φ x + x * deriv (deriv φ) x =
      x * ((g x + β * (φ x ^ 2 - 1)) * φ x) :=
    fun x hx => by
      simpa only [mul_add, mul_inv_cancel_left₀ (ne_of_gt (hsubac hx)), add_comm]
        using congrArg (fun z => x * z) (heq x (hsubac hx))
  have hpnonpos : ∀ x ∈ Icc a c, deriv (fun t => t * deriv φ t) x ≤ 0 :=
    fun x hx => ((hpD x hx).deriv.trans (hflux x hx)).le.trans
      (mul_nonpos_of_nonneg_of_nonpos (hsubac hx).le
        (mul_nonpos_of_nonpos_of_nonneg (hq x hx) (hφ0 x (hsubac hx))))
  have hpanti : AntitoneOn (fun t => t * deriv φ t) (Icc a c) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a c)
      (fun x hx => (hpD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hpD x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => hpnonpos x (interior_subset hx))
  have hlast : c * deriv φ c ≤ a * deriv φ a :=
    hpanti ⟨le_rfl, hc.1.1⟩ ⟨hc.1.1, le_rfl⟩ hc.1.1
  have hstart : a * deriv φ a < 0 := mul_neg_of_pos_of_neg ha hneg
  exact (not_lt_of_ge (le_refl (0 : ℝ))) (by simpa only [hczero, mul_zero] using hlast.trans_lt hstart)

end GiantVortex.RadialScalarTurn
end
