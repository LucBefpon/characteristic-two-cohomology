import PhaseTwo.CommScheme
import CharTwo.DescentSmooth
import CharTwo.LocalSmoothGroup

/-! # Descent of a subgroup with a known field of definition of its equations -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {L : Type} [Field L] [Algebra K L]
    {I : Ideal A} {E : Subgroup ((G.extendField L).Point L)}
    (hi : I.map (Scalar.incl K L A) = Hull.ideal E)

include hi

theorem equations_test {R : Type} [CommRing R] [Algebra K R] (x : G.Point R) :
    Commutator.pointHom L x ∈ ((Hull.incl E).point (R := L ⊗[K] R)).range ↔
      I ≤ RingHom.ker x.eval.toRingHom := by
  rw [Hull.points]
  change Hull.ideal E ≤ RingHom.ker (Commutator.extendPoint L x).eval.toRingHom ↔ _
  rw [← hi,Ideal.map_le_iff_le_comap]
  constructor
  · intro h a ha
    have he : (Commutator.extendPoint L x).eval (Scalar.incl K L A a) = 0 := h ha
    rw [Commutator.extend_eval] at he
    exact (Scalar.Extends.original K L R).injective (he.trans (map_zero _).symm)
  intro h a ha
  change (Commutator.extendPoint L x).eval (Scalar.incl K L A a) = 0
  rw [Commutator.extend_eval,show x.eval a = 0 from h ha,map_zero]

def descend : G.SubgroupEquations where
  ideal := I
  points R _ _ := ((Hull.incl E).point (R := L ⊗[K] R)).range.comap (Commutator.pointHom L)
  test _ _ _ x := equations_test hi x

theorem descend_extension (S : Type) [CommRing S] [Algebra L S] :
    (((descend hi).incl.scalarExtension L).point (R := S)).range =
      ((Hull.incl E).point (R := S)).range := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Subgroup.ext
  intro x
  rw [Hull.points]
  change _ ↔ Hull.ideal E ≤ RingHom.ker x.eval.toRingHom
  rw [← hi,Ideal.map_le_iff_le_comap]
  change _ ↔ (descend hi).ideal ≤ RingHom.ker (G.restrictPoint L S x).eval.toRingHom
  rw [← (descend hi).test S,← (descend hi).range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,((descend hi).incl.scalarExtension_point L y).symm⟩
  rintro ⟨y,hy⟩
  refine ⟨((descend hi).scheme.restrictPoint L S).symm y,(G.restrictPoint L S).injective ?_⟩
  rw [(descend hi).incl.scalarExtension_point L,MulEquiv.apply_symm_apply,hy]

theorem descend_iso :
    ∃ e : (Hull.scheme E).Isomorphism ((descend hi).scheme.extendField L),
      ((descend hi).incl.scalarExtension L).comp e.hom = Hull.incl E := by
  have hc : (Hull.incl E).ClosedImmersion := Hull.onto E
  obtain ⟨u,v,h,_,hl,hr⟩ := hc.unique_of_range
    (ABReview.closed_scalar L (descend hi).immersion) (fun S _ _ => (descend_extension hi S).symm)
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem descend_smooth [Algebra.FiniteType K A] [IsAlgClosed L] [CharP L 2]
    (hc : (G.extendField L).Connected (E : Set ((G.extendField L).Point L))) : (descend hi).scheme.Smooth := by
  obtain ⟨e,_⟩ := descend_iso hi
  let := (descend hi).immersion.finite_type
  let := Hull.domain E hc
  let := Function.Injective.isDomain _ e.coordinates.injective
  apply Smooth.descend (L := L)
  intro R S _ _ _ _ q
  exact ((descend hi).scheme.extendField L).smooth_of_domain q

end PhaseTwo.UpperField
