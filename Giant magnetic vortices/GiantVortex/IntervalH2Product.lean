module

public import GiantVortex.IntervalH2ProductJets
public import GiantVortex.IntervalH2Identification

/-! Scalar H² is closed under pointwise multiplication, with its unchanged weak-jet norm. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {a b : ℝ}

/-- Multiplication on the full scalar Sobolev space, using the literal Leibniz jet. -/
def product (hab : a < b) (u v : IntervalH2 ℝ a b) : IntervalH2 ℝ a b :=
  ⟨productJet hab u v, productJet_weak_identity hab u v⟩

@[simp] theorem component_product_zero (hab : a < b) (u v : IntervalH2 ℝ a b) :
    component 0 (product hab u v) =
      scalarMultiply hab (representative hab 0 u) (component 0 v) := rfl

@[simp] theorem component_product_one (hab : a < b) (u v : IntervalH2 ℝ a b) :
    component 1 (product hab u v) =
      scalarMultiply hab (representative hab 1 u) (component 0 v) +
      scalarMultiply hab (representative hab 0 u) (component 1 v) := rfl

@[simp] theorem component_product_two (hab : a < b) (u v : IntervalH2 ℝ a b) :
    component 2 (product hab u v) =
      scalarMultiply hab (representative hab 0 v) (component 2 u) +
      (2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v) +
      scalarMultiply hab (representative hab 0 u) (component 2 v) := rfl

/-- Its continuous value is the ordinary pointwise product, including at both endpoints. -/
@[simp] theorem representative_product (hab : a < b) (u v : IntervalH2 ℝ a b) :
    representative hab 0 (product hab u v) = representative hab 0 u * representative hab 0 v := by
  symm
  apply (representative_iff hab 0 _ _).mpr
  filter_upwards [coeFn_scalarMultiply hab (representative hab 0 u) (component 0 v),
    represents_representative hab 0 v] with x hx hv
  intro hm
  have hv' : component 0 v x = representative hab 0 v ⟨x, hm⟩ := hv hm
  exact hx.trans (by rw [show extend hab (representative hab 0 u) x =
    representative hab 0 u ⟨x, hm⟩ from extend_apply hab _ ⟨x, hm⟩, hv']; rfl)

/-- The original sum-of-squares Sobolev norm has an interval-dependent product bound. -/
theorem norm_product_le (hab : a < b) (u v : IntervalH2 ℝ a b) :
    ‖product hab u v‖ ≤ (7 * traceConstant a b) * ‖u‖ * ‖v‖ := by
  have h0 := norm_scalarMultiply_representative_le hab 0 0 u v
  have h10 := norm_scalarMultiply_representative_le hab 1 0 u v
  have h01 := norm_scalarMultiply_representative_le hab 0 1 u v
  have h02 := norm_scalarMultiply_representative_le hab 0 2 u v
  have h11 := norm_scalarMultiply_representative_le hab 1 1 u v
  have h20 := norm_scalarMultiply_representative_le hab 0 2 v u
  have h := norm_le_component_sum (product hab u v)
  rw [component_product_zero, component_product_one, component_product_two] at h
  have hs : ‖(2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v)‖ =
      2 * ‖scalarMultiply hab (representative hab 1 u) (component 1 v)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have ha := norm_add_le (scalarMultiply hab (representative hab 1 u) (component 0 v))
    (scalarMultiply hab (representative hab 0 u) (component 1 v))
  have hb := norm_add_le
    (scalarMultiply hab (representative hab 0 v) (component 2 u) +
      (2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v))
    (scalarMultiply hab (representative hab 0 u) (component 2 v))
  have hc := norm_add_le (scalarMultiply hab (representative hab 0 v) (component 2 u))
    ((2 : ℝ) • scalarMultiply hab (representative hab 1 u) (component 1 v))
  rw [hs] at hc
  nlinarith only [h, h0, h10, h01, h02, h11, h20, ha, hb, hc]

theorem product_comm (hab : a < b) (u v : IntervalH2 ℝ a b) :
    product hab u v = product hab v u := by
  apply representative_zero_injective hab
  simp only [representative_product, mul_comm]

theorem product_assoc (hab : a < b) (u v w : IntervalH2 ℝ a b) :
    product hab (product hab u v) w = product hab u (product hab v w) := by
  apply representative_zero_injective hab
  simp only [representative_product, mul_assoc]

theorem product_add_left (hab : a < b) (u v w : IntervalH2 ℝ a b) :
    product hab (u + v) w = product hab u w + product hab v w := by
  apply representative_zero_injective hab
  simp only [representative_product, representative_add, add_mul]

theorem product_add_right (hab : a < b) (u v w : IntervalH2 ℝ a b) :
    product hab u (v + w) = product hab u v + product hab u w := by
  apply representative_zero_injective hab
  simp only [representative_product, representative_add, mul_add]

theorem product_smul_left (hab : a < b) (c : ℝ) (u v : IntervalH2 ℝ a b) :
    product hab (c • u) v = c • product hab u v := by
  apply representative_zero_injective hab
  simp only [representative_product, representative_smul, smul_mul_assoc]

theorem product_smul_right (hab : a < b) (c : ℝ) (u v : IntervalH2 ℝ a b) :
    product hab u (c • v) = c • product hab u v := by
  apply representative_zero_injective hab
  simp only [representative_product, representative_smul, mul_smul_comm]

/-- The algebra operation is genuinely bounded bilinear; the carrier and norm are not rescaled. -/
def productCLM (hab : a < b) : IntervalH2 ℝ a b →L[ℝ] IntervalH2 ℝ a b →L[ℝ]
    IntervalH2 ℝ a b :=
  (LinearMap.mk₂ ℝ (product hab) (product_add_left hab) (product_smul_left hab)
    (product_add_right hab) (product_smul_right hab)).mkContinuous₂ (7 * traceConstant a b)
      (norm_product_le hab)

@[simp] theorem productCLM_apply (hab : a < b) (u v : IntervalH2 ℝ a b) :
    productCLM hab u v = product hab u v := rfl

end GiantVortex.IntervalH2Analysis
end
