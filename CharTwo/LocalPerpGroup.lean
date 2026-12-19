import CharTwo.LocalCascadeMap
import CharTwo.JointGeometry

/-!
# Closed subgroup realizations of the lower-rank law

For an actual affine group morphism the square identity is automatic.
A closed immersion gives the required injection on tangent spaces.
The lower-rank induction uses the genuine cup cohomology of this group
and the dimension statement for its own character lattice.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {H : AffineGroup K B} {E : H.Flag} {e : E.Data} {q : e.RootGroups}
    {a : F.P} {I : Type}

theorem Hom.inj_tangent (i : H.Hom G) (hs : Function.Surjective i.pull) :
    Function.Injective i.tangent := by
  intro x y he
  apply Subtype.ext
  apply Dual.ext
  intro b
  obtain ⟨u,rfl⟩ := hs b
  rw [← i.tangent_apply,← i.tangent_apply,he]

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def Hom.closed_model (i : H.Hom G) (hs : Function.Surjective i.pull)
    {M : Submodule K G.lie} (he : i.tangent.range = M) :
    G.SubspaceModel H.model.law M where
  incl := i.tangent
  inj := i.inj_tangent hs
  space := he
  square w := by
    change G.rsq (i.tangent w) = i.tangent (H.model.squareMap w)
    rw [H.model_rsq]
    exact (i.tangent_sq w).symm

variable [IsAlgClosed K]

theorem domain_of_joint {s : H.Smooth} (h : H.TheoremAAt s ∧ e.TheoremBAt s) :
    H.model.law.Domain e.D := by
  let := h.1.cohomology_ring.domain
  change IsDomain H.polyD.H ∧ ringKrullDim H.polyD.H = ↑e.D
  exact ⟨Function.Injective.isDomain H.comparison.symm H.comparison.symm.injective,
    H.comparison.symm.toRingEquiv.ringKrullDim.trans h.2.cohomology_dimension⟩

namespace Flag.Data.CorootBasis

structure Placement (C : d.CorootBasis I) (p : d.RootGroups) (a : F.P) (e : E.Data) where
  incl : H.Hom G
  closed : Function.Surjective incl.pull
  space : incl.tangent.range = C.levi p a
  restrict : F.P →ₗ[ℤ] E.P
  roots : d.PerpRestriction e a restrict

namespace Placement
variable {C : d.CorootBasis I} (L : C.Placement p a e) (g : d.DominantRoot a)
include L g

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem smaller : e.N < d.N := g.lowerN L.roots

variable [IsDomain A]

theorem domain (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hr : e.cascade.card = e.r) {s : H.Smooth} (ih : H.TheoremAAt s ∧ e.TheoremBAt s) :
    C.PerpendicularDomain p a := by
  refine ⟨H.lie,H.Index,inferInstance,inferInstance,inferInstance,H.model.law,⟨L.incl.closed_model L.closed L.space⟩,?_⟩
  rw [g.lowerD L.roots h ht hr]
  exact domain_of_joint ih

end Placement
end Flag.Data.CorootBasis
end
end CharTwo.AffineGroup
