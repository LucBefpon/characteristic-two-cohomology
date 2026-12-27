import QuotAtlasComposition
import CharTwo.VertexOrbitOpenQuotient
import Mathlib.GroupTheory.Coset.Defs

/-! The actual presheaf of left cosets by a closed subgroup. Its
inclusion in the represented quotient is injective on every ring and
surjective fppf locally. No normality of the subgroup is used. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A S T B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : G.SubgroupEquations} {P Q : Target K}
    {π : Morphism (groupFunctor G) P}

abbrev Cosets (J : G.SubgroupEquations) (S : Type) [CommRing S] [Algebra K S] :=
  G.Point S ⧸ J.points S

def cosetMap (J : G.SubgroupEquations) (l : S →ₐ[K] T) : Cosets J S → Cosets J T :=
  Quotient.map' (Point.extend l) (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa only [map_mul,map_inv] using J.extend l _ h)

theorem cosetMap_id (x : Cosets J S) : cosetMap J (AlgHom.id K S) x = x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rfl

theorem cosetMap_comp (l : S →ₐ[K] T) (v : T →ₐ[K] B) (x : Cosets J S) :
    cosetMap J (v.comp l) x = cosetMap J v (cosetMap J l x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rfl

def cosetPoint (h : Homogeneous J π) (S : Type) [CommRing S] [Algebra K S] :
    Cosets J S → P.obj S :=
  fun c => Quotient.liftOn' c (fun g => π.app g) (fun g k e => (h.fibers g k).mpr
    (QuotientGroup.leftRel_apply.mp e))

theorem cosetPoint_injective (h : Homogeneous J π) :
    Function.Injective (cosetPoint h S) := by
  intro a b
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective b
  exact fun e => QuotientGroup.eq.mpr ((h.fibers g k).mp e)

theorem cosetPoint_natural (h : Homogeneous J π) (l : S →ₐ[K] T) (x : Cosets J S) :
    P.map l (cosetPoint h S x) = cosetPoint h T (cosetMap J l x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact π.nat l g

theorem cosetPoint_geometric (h : Homogeneous J π) (L : Type)
    [Field L] [IsAlgClosed L] [Algebra K L] : Function.Bijective (cosetPoint h L) := by
  refine ⟨cosetPoint_injective h,fun p => ?_⟩
  obtain ⟨x,hx⟩ := h.geometric p
  exact ⟨QuotientGroup.mk x,hx⟩

theorem cosetPoint_local (h : Homogeneous J π) (p : P.obj S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (l : S →ₐ[K] T) (x : Cosets J T),
      Fppf l.toRingHom ∧ P.map l p = cosetPoint h T x := by
  obtain ⟨T,_,_,l,g,hl,hg,_⟩ := h.cover p
  exact ⟨T,_,_,l,QuotientGroup.mk g,hl,hg⟩

/-- Test the sheafification universal property directly on a family of
functions from ordinary cosets, with no descent already built into it. -/
theorem cosetPoint_universal (h : Homogeneous J π)
    (φ : ∀ (S : Type) [CommRing S] [Algebra K S], Cosets J S → Q.obj S)
    (nat : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (l : S →ₐ[K] T) (x : Cosets J S), Q.map l (φ S x) = φ T (cosetMap J l x)) :
    ∃! f : Morphism P Q, ∀ {S : Type} [CommRing S] [Algebra K S] (x : Cosets J S),
      f.app (cosetPoint h S x) = φ S x := by
  let u : Morphism (groupFunctor G) Q := {
    app := fun g => φ _ (QuotientGroup.mk g)
    nat := fun l g => nat l (QuotientGroup.mk g) }
  have inv : Invariant J u := by
    intro S _ _ g j hj
    exact congrArg (φ S) (QuotientGroup.eq.mpr (show (g*j)⁻¹*g ∈ J.points S from by
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
      exact (J.points S).inv_mem hj))
  obtain ⟨f,hf,hu⟩ := h.quotient inv
  refine ⟨f,?_,fun f' hf' => hu f' (Morphism.ext fun g => hf' (QuotientGroup.mk g))⟩
  intro S _ _ x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (fun a : Morphism (groupFunctor G) Q => a.app g) hf

#print axioms cosetPoint_injective
#print axioms cosetPoint_natural
#print axioms cosetPoint_geometric
#print axioms cosetPoint_local
#print axioms cosetPoint_universal

end
end QuotAtlas
