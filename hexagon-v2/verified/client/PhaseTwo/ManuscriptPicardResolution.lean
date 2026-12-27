import PhaseTwo.ManuscriptPicardIncidence

/-!
# Springer presentation from the split group and Borel subgroup

The group, radical and Borel products are smooth and geometrically
connected. This gives normality of the source and geometric integrality
of the target, without a perfect ground field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

def Resolution (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ (S D : Type) (_ : CommRing S) (_ : Algebra K S) (_ : IsDomain S)
    (_ : IsIntegrallyClosed S) (_ : CommRing D) (_ : Algebra K D) (_ : IsDomain D)
    (q : A →ₐ[K] S) (l r : S →ₐ[K] D),
    Function.Injective q ∧ Covers q.toRingHom ∧ GenericTransitive q l r ∧
      Nonempty (Presentation q l r) ∧ ∀ (L : Type) [Field L] [Algebra K L], IsDomain (L ⊗[K] S)

namespace Resolution

theorem domain (h : Resolution K A) : IsDomain A := by
  obtain ⟨S,D,_,_,_,_,_,_,_,q,_,_,hq,_⟩ := h
  exact Function.Injective.isDomain q hq

theorem geometric (L : Type) [Field L] [Algebra K L] (h : Resolution K A) :
    IsDomain (L ⊗[K] A) := by
  obtain ⟨S,D,_,_,_,_,_,_,_,q,_,_,hq,_,_,_,hg⟩ := h
  let := hg L
  exact Function.Injective.isDomain _ (extension_inj L hq)

theorem reindex (e : A ≃ₐ[K] B) (h : Resolution K B) : Resolution K A := by
  obtain ⟨S,D,_,_,_,_,_,_,_,q,l,r,hq,hc,ht,⟨d⟩,hg⟩ := h
  refine ⟨S,D,_,_,inferInstance,inferInstance,_,_,inferInstance,q.comp e.toAlgHom,l,r,hq.comp e.injective,?_,?_,?_,hg⟩
  · intro I hI
    obtain ⟨J,hJ,hj⟩ := hc (I.comap e.symm.toRingEquiv.toRingHom) (hI.comap _)
    refine ⟨J,hJ,Ideal.ext fun a => ?_⟩
    change e a ∈ J.comap q.toRingHom ↔ _
    rw [hj]
    change e.symm (e a) ∈ I ↔ _
    rw [e.symm_apply_apply]
  · intro T _ _ f g he hu
    apply ht T f g
    · intro b
      obtain ⟨a,rfl⟩ := e.surjective b
      exact he a
    intro b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    exact hu a (fun h => hb (by rw [h,map_zero]))
  exact ⟨⟨⟨d.d,d.one,fun a => d.zero (e a)⟩,fun a => d.over (e a),d.e,d.one',d.left,d.right⟩⟩

end Resolution

structure BorelData (p : ℕ) (i : N.Hom G) (j : H.Hom G) : Prop where
  upper : Upper p i
  subgroup : j.ClosedImmersion
  smooth : SmoothConnected H
  normalizes : Normalizes i j
  incidence : UniqueFlag p i j

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem BorelData.resolution (h : SmoothConnected G) (d : BorelData p i j) :
    Resolution K (Coord p G) := by
  let := d.upper.closed.finite_type
  let := d.subgroup.finite_type
  let S := A ⊗[K] C
  let D := S ⊗[K] B
  let P := Product.tensor K A C
  let Q := Product.tensor K S B
  let hs := h.product d.upper.space.group
  let hd := hs.product d.smooth
  let := tensor_finiteType (K := K) (A₁ := A) (A₂ := C)
  let := tensor_finiteType (K := K) (A₁ := S) (A₂ := B)
  let := hs.domain p
  let := hs.normal p
  let := hd.domain p
  obtain ⟨r,hr⟩ := Transition.exists_right P Q d.upper.closed d.normalizes
  refine ⟨S,D,_,_,inferInstance,inferInstance,_,_,inferInstance,d.upper.project P,Q.left,r,
    d.upper.injective P,d.upper.covers P,hr.transitive d.upper d.incidence,
    hr.presentation d.upper,fun L _ _ => ?_⟩
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact (hs.extend L).domain p

end PhaseTwo.ManuscriptPicard.Unipotent
