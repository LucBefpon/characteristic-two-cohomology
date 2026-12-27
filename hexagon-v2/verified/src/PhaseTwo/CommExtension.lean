import PhaseTwo.CommScheme
import PhaseTwo.ResidualReductive
import CharTwo.DescentReductive

/-!
# Extension of scalars of the derived subgroup

Over every algebraically closed extension, the subgroup represents
the reduced hull of the commutators. Reductivity descends along the
algebraic closure, with no separability hypothesis.
-/
namespace PhaseTwo.Commutator
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct commutatorElement
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {R : Type} [CommRing R] [Algebra K R]

variable {B : Type} [CommRing B] [Algebra K B] {Y : AffineGroup K B}

theorem iso_points (e : Y.Isomorphism G) (R : Type) [CommRing R] [Algebra K R] :
    Function.Bijective (e.hom.point (R := R)) := by
  have hl : Function.LeftInverse (e.inv.point (R := R)) e.hom.point := fun x =>
    congrArg (fun f : Y.Hom Y => f.point x) e.left
  have hr : Function.RightInverse (e.inv.point (R := R)) e.hom.point := fun x =>
    congrArg (fun f : G.Hom G => f.point x) e.right
  exact ⟨hl.injective,hr.surjective⟩

theorem reductive_iso [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] (e : Y.Isomorphism G) (red : Y.Reductive) : G.Reductive := by
  let := red.domain
  let := Function.Injective.isDomain _ e.coordinates.injective
  exact Residual.reductive (Residual.no_unipotent_of_bijective (Residual.no_unipotent red)
    e.hom.point (iso_points e K))

variable (L : Type) [Field L] [Algebra K L] [CharP K 2] [Algebra.FiniteType K A]

theorem scalar_range (red : G.Reductive)
    (S : Type) [CommRing S] [Algebra L S] (x : (G.extendField L).Point S) :
    x ∈ (((incl red).scalarExtension L).point (R := S)).range ↔
      ideal (G.extendField L) ≤ RingHom.ker x.eval.toRingHom := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← ideal_extend,Ideal.map_le_iff_le_comap]
  change _ ↔ ideal G ≤ RingHom.ker (G.restrictPoint L S x).eval.toRingHom
  rw [← points red]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,((incl red).scalarExtension_point L y).symm⟩
  rintro ⟨y,hy⟩
  refine ⟨((group red).restrictPoint L S).symm y,(G.restrictPoint L S).injective ?_⟩
  rw [(incl red).scalarExtension_point L,MulEquiv.apply_symm_apply,hy]

theorem base_change (red : G.Reductive) [CharP L 2] :
    ∃ e : ((group red).extendField L).Isomorphism (group (red.extendField L)),
      (incl (red.extendField L)).comp e.hom = (incl red).scalarExtension L := by
  obtain ⟨u,v,h,_,hl,hr⟩ := (ABReview.closed_scalar L (closed red)).unique_of_range
    (closed (red.extendField L)) (by
      intro S _ _
      exact Subgroup.ext fun x => (scalar_range L red S x).trans (points _ x).symm)
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem geometric (red : G.Reductive) [IsAlgClosed L] [CharP L 2] :
    ∃ e : (Hull.scheme (_root_.commutator ((G.extendField L).Point L))).Isomorphism
        ((group red).extendField L),
      ((incl red).scalarExtension L).comp e.hom =
        Hull.incl (_root_.commutator ((G.extendField L).Point L)) := by
  let H := _root_.commutator ((G.extendField L).Point L)
  have hh : (Hull.incl H).ClosedImmersion := Hull.onto H
  have hs := (G.extendField L).separating_of_smooth (red.extendField L).smooth
  obtain ⟨u,v,h,_,hl,hr⟩ := hh.unique_of_range (ABReview.closed_scalar L (closed red)) (by
    intro S _ _
    apply Subgroup.ext
    intro x
    rw [Hull.points,scalar_range,ideal_hull hs]
    rfl)
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem reductive (red : G.Reductive) : (group red).Reductive := by
  let L := AlgebraicClosure K
  let := finite red
  obtain ⟨e,_⟩ := geometric L red
  exact Reductive.descend (reductive_iso e (Derived.derived_reductive (red.extendField L)))

end
end PhaseTwo.Commutator
