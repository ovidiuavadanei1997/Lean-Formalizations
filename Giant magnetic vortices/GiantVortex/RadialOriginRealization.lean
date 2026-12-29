module

public import GiantVortex.RadialPositiveRayCongruence
public import Mathlib.Logic.Function.Basic

/-! Endpoint-only representative congruence; ordinary infrastructure. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOriginNormalization

theorem continuousOn_closed_ray_of_trace {f : ℝ → ℝ} {L : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (htrace : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) (hf0 : f 0 = L) :
    ContinuousOn f (Ici 0) := by
  have hzero : ContinuousWithinAt f (Ioi 0) 0 := by simpa only [ContinuousWithinAt, hf0] using htrace
  have hset : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext r; simp only [mem_Ici, mem_insert_iff, mem_Ioi, le_iff_eq_or_lt, eq_comm]
  have hclosedzero : ContinuousWithinAt f (Ici 0) 0 := by simpa only [hset] using hzero.insert
  intro r hr
  rcases hr.eq_or_lt with hr | hr
  · simpa only [← hr] using hclosedzero
  · exact ((hf r hr).continuousAt (isOpen_Ioi.mem_nhds hr)).continuousWithinAt

theorem exists_origin_realization_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U)
    (hminU : ∀ Z, RadialAdmissible n β Z →
      radialEnergy n β U ≤ radialEnergy n β Z) :
    ∃ V : (ℝ → ℝ) × (ℝ → ℝ),
      (∀ r : ℝ, r ≠ 0 → V.1 r = U.1 r ∧ V.2 r = U.2 r) ∧
      EqOn U.1 V.1 (Ioi 0) ∧ EqOn U.2 V.2 (Ioi 0) ∧
      V.1 0 = 0 ∧ V.2 0 = 1 ∧
      ContinuousOn V.1 (Ici 0) ∧ ContinuousOn V.2 (Ici 0) ∧
      RadialAdmissible n β V ∧ radialEnergy n β V = radialEnergy n β U ∧
      (∀ Z, RadialAdmissible n β Z →
        radialEnergy n β V ≤ radialEnergy n β Z) := by
  classical
  let V : (ℝ → ℝ) × (ℝ → ℝ) := (Function.update U.1 0 0, Function.update U.2 0 1)
  have hnonzero : ∀ r : ℝ, r ≠ 0 → V.1 r = U.1 r ∧ V.2 r = U.2 r := fun r hr => ⟨Function.update_of_ne hr 0 U.1, Function.update_of_ne hr 1 U.2⟩
  have hφ : EqOn U.1 V.1 (Ioi 0) := fun r hr => (hnonzero r hr.ne').1.symm
  have ha : EqOn U.2 V.2 (Ioi 0) := fun r hr => (hnonzero r hr.ne').2.symm
  have hφ0 : V.1 0 = 0 := Function.update_self 0 0 U.1
  have ha0 : V.2 0 = 1 := Function.update_self 0 1 U.2
  have hV : RadialAdmissible n β V := (radialAdmissible_iff_of_eqOn_positive hφ ha).mp hU
  have henergy : radialEnergy n β V = radialEnergy n β U := (radialEnergy_eq_of_eqOn_positive hφ ha).symm
  have hminV : ∀ Z, RadialAdmissible n β Z → radialEnergy n β V ≤ radialEnergy n β Z := (full_minimum_iff_of_eqOn_positive hφ ha).mp hminU
  have hφC : ContinuousOn V.1 (Ici 0) := continuousOn_closed_ray_of_trace hV.1 hV.2.2.2.2.1 hφ0
  have haC : ContinuousOn V.2 (Ici 0) := continuousOn_closed_ray_of_trace hV.2.1 hV.2.2.2.2.2.1 ha0
  exact ⟨V, hnonzero, hφ, ha, hφ0, ha0, hφC, haC, hV, henergy, hminV⟩

theorem origin_realizations_eqOn_closed_ray
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0))
    (hφ0 : U.1 0 = V.1 0) (ha0 : U.2 0 = V.2 0) :
    EqOn U.1 V.1 (Ici 0) ∧ EqOn U.2 V.2 (Ici 0) := by
  have hφclosed : EqOn U.1 V.1 (Ici 0) := fun r hr => hr.eq_or_lt.elim (fun heq => by simpa only [← heq] using hφ0) (fun hr => hφ hr)
  have haclosed : EqOn U.2 V.2 (Ici 0) := fun r hr => hr.eq_or_lt.elim (fun heq => by simpa only [← heq] using ha0) (fun hr => ha hr)
  exact ⟨hφclosed, haclosed⟩

end GiantVortex.RadialOriginNormalization
end
