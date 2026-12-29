module

public import GiantVortex.NonlinearLeftSourceMaps
public import GiantVortex.HalfLineGaussianForcing
public import GiantVortex.IntervalJetCalculus

/-! Restricting both physical profiles and the background commutes exactly
with the two nonlinear source polynomials. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem nonlinear_source_restriction {K T β : ℝ} (hKT : K ≤ T)
    (G φ h : C(Ici K,ℝ)) (Gf φf hf : C(Icc K T,ℝ))
    (hG : ∀ x : Icc K T, Gf x = G ⟨x,x.property.1⟩)
    (hφ : ∀ x : Icc K T, φf x = φ ⟨x,x.property.1⟩)
    (hh : ∀ x : Icc K T, hf x = h ⟨x,x.property.1⟩) :
    ∀ s ∈ Icc K T,
      IccExtend hKT (scalarSourceMap β Gf φf hf) s =
        HalfLineC1.extend (scalarSourceMap β G φ h) s ∧
      IccExtend hKT (magneticSourceMap Gf φf hf) s =
        HalfLineC1.extend (magneticSourceMap G φ h) s := by
  intro s hs
  rw [IccExtend_of_mem hKT _ hs,IccExtend_of_mem hKT _ hs,
    HalfLineC1.extend_coe (scalarSourceMap β G φ h) ⟨s,hs.1⟩,
    HalfLineC1.extend_coe (magneticSourceMap G φ h) ⟨s,hs.1⟩]
  simp only [scalarSourceMap_apply,magneticSourceMap_apply,hG,hφ,hh,and_self]

end GiantVortex.NonlinearLeft
end
