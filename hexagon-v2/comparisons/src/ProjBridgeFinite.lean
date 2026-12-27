import ProjBridgeBound
import ProjBridgeAmbient

/-! Finite generation over an algebraically closed field of characteristic
two. The valuative argument only uses coverage by positive powers. -/
noncomputable section
namespace ProjBridge
open Char2Atlas CharTwo Polynomial
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} {D : LineBundleCover P.stalks κ}

theorem finite_sections (ha : Ample D) :
    ∃ B : Subalgebra K (SectionAlgebra D), Algebra.FiniteType K B ∧
      ∀ x : Y, ∃ (d : ℕ) (_ : 0 < d) (s : Global D d), x ∈ nonvanishing s ∧ entry D d s ∈ B := by
  classical
  let := ha.1
  choose d hd s hs using ha.2
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (nonvanishing (s y) : Set Y)) (fun y => (nonvanishing (s y)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,(hs x).1⟩)
  let v (i : ↥u) := entry D (d i.val) (s i.val)
  refine ⟨Algebra.adjoin K (Set.range v), Algebra.FiniteType.adjoin_of_finite (Set.finite_range _),
    fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hu (Set.mem_univ x))
  exact ⟨d i, hd i, s i, hx, Algebra.subset_adjoin ⟨⟨i,hi⟩,rfl⟩⟩

namespace Coordinates
variable [PreirreducibleSpace Y] [Nonempty ι] [Finite ι] [∀ i, IsFractionRing (T i) E]
    (p : Coordinates T) (a : P.Cover T) {M : CartierData P.stalks} {r : κ → E}
    (h : D.Presentation M r) (y : Y)

include p a h y in
theorem integral (B : Subalgebra K (SectionAlgebra D))
    (hb : ∀ x : Y, ∃ (d : ℕ) (_ : 0 < d) (s : Global D d),
      x ∈ nonvanishing s ∧ entry D d s ∈ B) : Algebra.IsIntegral B (SectionAlgebra D) := by
  let F := FractionRing E[X]
  let f := IsScalarTower.toAlgHom K E[X] F
  have hf : Function.Injective f := IsFractionRing.injective E[X] F
  let j := f.comp (Presentation.polynomial h y)
  have hj : Function.Injective j := hf.comp (Presentation.polynomial_injective h y)
  let := (j.comp B.val).toRingHom.toAlgebra
  let : IsScalarTower K B F := IsScalarTower.of_algebraMap_eq
    fun k => ((j.comp B.val).commutes k).symm
  constructor
  intro z
  apply RingHom.IsIntegralElem.of_map (g := j.toRingHom) hj
  change IsIntegral B (j z)
  apply Valuative.integral
  intro V hv
  obtain ⟨x,hx⟩ := p.bounded_stalk (f.comp CAlgHom) (V.restrictScalars K) hv a
  obtain ⟨d,hd,s,hs,he⟩ := hb x
  have hu : j (entry D d s) ∈ V := V.algebraMap_mem ⟨_,he⟩
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact V.zero_mem
  | add z w hz hw => rw [map_add]; exact V.add_mem hz hw
  | of n t => exact Presentation.bounded_at h y f (V.restrictScalars K) hv hx s hd hs hu t

variable [CharP K 2] [IsAlgClosed K]

include p a h y in
theorem finite_over_sections (ha : Ample D) :
    Algebra.FiniteType K (SectionAlgebra D) ∧
    ∃ B : Subalgebra K (SectionAlgebra D), Algebra.FiniteType K B ∧
      Module.Finite B (SectionAlgebra D) ∧ ∀ x : Y, ∃ (d : ℕ) (_ : 0 < d) (s : Global D d),
        x ∈ nonvanishing s ∧ entry D d s ∈ B := by
  obtain ⟨B,hB,hb⟩ := finite_sections ha
  let i := Classical.arbitrary ι
  let := p.finite i
  obtain ⟨A,hA,ha'⟩ := affine_ambient (a.charts i) M
  let j := (Subalgebra.inclusion ha').comp (Presentation.compare h y)
  have hj : Function.Injective j :=
    (Subalgebra.inclusion_injective ha').comp (Presentation.bijective h y).injective
  let := Function.Injective.isDomain j hj
  let := p.integral a h y B hb
  let ft := Normalization.finiteType B j hj
  let : Algebra.FiniteType B (SectionAlgebra D) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K B (SectionAlgebra D)
  exact ⟨ft,B,hB,Algebra.IsIntegral.finite,hb⟩

include p a in
theorem every_ample (g : GlobalSections P.stalks) (ha : Ample D) :
    Algebra.FiniteType K (SectionAlgebra D) ∧ StronglyFRegular (SectionAlgebra D) := by
  let c := a.charts (Classical.arbitrary ι)
  obtain ⟨M,r,h⟩ := D.present c
  let y := c.pt ⊥
  obtain ⟨ft,_⟩ := p.finite_over_sections a h y ha
  let := Function.Injective.isDomain _ (Presentation.polynomial_injective h y)
  exact ⟨ft, StronglyFRegular.of_affine K (Presentation.strong h y g)⟩

end Coordinates
end ProjBridge
end
