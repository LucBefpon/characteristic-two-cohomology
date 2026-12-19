import CharTwo.DescentSmooth
import CharTwo.LocalRadicalReduction
import CharTwo.LocalGeometricGroup
import CharTwo.SymbolIndexReductive

/-!
# A single algebraic closure suffices for the group hypotheses

The criterion uses geometric reducedness, connectedness and the
absence of connected normal unipotent subgroups, all over one field.
The unipotence test uses nilpotence in a faithful regular representation.
The equivalence includes descent of formal smoothness.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}

theorem Reductive.descend [Algebra.IsAlgebraic K L] (h : (G.extendField L).Reductive) :
    G.Reductive := by
  refine ⟨Smooth.descend (G := G) h.smooth,?_,?_⟩
  · intro M _ _ _
    let f : L →ₐ[K] M := IsAlgClosed.lift
    let : Algebra L M := f.toRingHom.toAlgebra
    let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    have e := (h.connected M).restrictPoint_image L
    rwa [Set.image_univ,(G.restrictPoint L M).surjective.range_eq] at e
  intro M _ _ _ U hn hU hc hu
  let i : L →ₐ[K] M := IsAlgClosed.lift
  let : Algebra L M := i.toRingHom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let f := (G.restrictPoint L M).symm
  have hU' : (G.extendField L).Closed (U.map f.toMonoidHom : Set ((G.extendField L).Point M)) := by
    rw [Subgroup.map_equiv_eq_comap_symm']
    exact hU.restrictPoint L
  have he : U.map f.toMonoidHom = ⊥ := by
    apply h.radical M (U.map f.toMonoidHom) (hn.map f.toMonoidHom f.surjective) hU'
      (hc.restrictPoint_symm_image L)
    rintro _ ⟨u,hm,rfl⟩
    obtain ⟨n,h⟩ := hu u hm
    exact ⟨n,by rw [← map_pow,h,map_one]⟩
  exact Subgroup.map_injective (f := f.toMonoidHom) f.injective
    (he.trans (Subgroup.map_bot _).symm)

theorem reductive_iff_extend (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : G.Reductive ↔ (G.extendField L).Reductive :=
  ⟨Reductive.extendField L,Reductive.descend⟩

theorem separating.domain [Algebra.FiniteType K A] (hs : G.separating)
    (hc : G.Connected (Set.univ : Set (G.Point K))) : IsDomain A := by
  let H : Subgroup (G.Point K) := ⊤
  let := Hull.domain H hc
  refine Function.Injective.isDomain (Hull.π H) ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply hs
  intro x
  rw [map_zero]
  exact (Hull.zero_iff H a).mp ha _ (Subgroup.mem_top _)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem reductive_iff_closed [IsAlgClosed K] (G : AffineGroup K A) :
    G.Reductive ↔ IsReduced A ∧ G.Connected (Set.univ : Set (G.Point K)) ∧
      Hull.RationalRadical G := by
  constructor
  · intro h
    exact ⟨Smooth.reduced (G := G) h.smooth,h.connected K,h.radical K⟩
  rintro ⟨hr,hc,hu⟩
  let := G.separating_of_reduced.domain hc
  exact ⟨G.smooth_of_domain,G.separating_of_reduced.geometric,hu.geometric hc⟩

/-- A test using ordinary matrix unipotence and a single field of
geometric points. No lifting property or smoothness is assumed here. -/
structure MatrixCriterion (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] : Prop where
  reduced : IsReduced (L ⊗[K] A)
  connected : G.Connected (Set.univ : Set (G.Point L))
  radical : ∀ U : Subgroup (G.Point L), U.Normal → G.Closed (U : Set (G.Point L)) →
    G.Connected (U : Set (G.Point L)) → G.MatrixUnipotent U → U = ⊥

theorem reductive_iff_one_closure (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] : G.Reductive ↔ G.MatrixCriterion L := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := Algebra.FiniteType.baseChange (R := K) (A := A) L
  constructor
  · intro h
    exact ⟨Smooth.reduced (G := G.extendField L) (h.extendField L).smooth,
      h.connected L,fun U hn hc he hu =>
        h.radical L U hn hc he ((unipotent_iff_matrix U).mpr hu)⟩
  intro h
  rw [G.reductive_iff_extend L,(G.extendField L).reductive_iff_closed]
  refine ⟨h.reduced,?_,?_⟩
  · have e := h.connected.restrictPoint_symm_image L
    rwa [Set.image_univ,(G.restrictPoint L L).symm.surjective.range_eq] at e
  intro U hn hc he hu
  let f := G.restrictPoint L L
  have hb : U.map f.toMonoidHom = ⊥ := by
    apply h.radical _ (hn.map f.toMonoidHom f.surjective) (hc.restrictPoint_image L)
      (he.restrictPoint_image L) ((unipotent_iff_matrix _).mp _)
    rintro _ ⟨u,hm,rfl⟩
    obtain ⟨n,h⟩ := hu u hm
    exact ⟨n,by rw [← map_pow,h,map_one]⟩
  exact Subgroup.map_injective (f := f.toMonoidHom) f.injective
    (hb.trans (Subgroup.map_bot _).symm)

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Smooth.descend
#print axioms CharTwo.AffineGroup.reductive_iff_closed
#print axioms CharTwo.AffineGroup.reductive_iff_one_closure
