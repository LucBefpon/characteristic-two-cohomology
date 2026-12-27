import PhaseTwo.ManuscriptPicardResolution

/-!
# Galois splitting, geometric integrality and normality

A presentation over a finite Galois splitting field gives geometric
integrality over the ground field, hence compatibility of the reduced
unipotent variety with the algebraic closure. Only the normality of
the actual geometric unipotent variety is required.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

include L in
theorem Resolution.tower [IsGalois K E] [Algebra.FiniteType K A] (h : Resolution E (E ⊗[K] A))
    [IsIntegrallyClosed (L ⊗[K] A)] : Springer K A := by
  let e := Algebra.TensorProduct.cancelBaseChange K E L L A
  let := h.domain
  let := h.geometric L
  let := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  let := normal_ground (K := E) (L := L) (A := E ⊗[K] A)
  let := Algebra.FiniteType.isNoetherianRing E (E ⊗[K] A)
  obtain ⟨S,D,_,_,_,_,_,_,_,q,l,r,hq,hc,ht,hd,_⟩ := h
  exact ⟨E,_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    S,D,_,_,inferInstance,inferInstance,_,_,inferInstance,q,l,r,hq,hc,ht,hd⟩

def SplitBorel (p : ℕ) (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E] : Prop :=
  ∃ (B C : Type) (_ : CommRing B) (_ : Algebra E B) (_ : CommRing C) (_ : Algebra E C)
    (H : AffineGroup E B) (N : AffineGroup E C)
    (i : N.Hom (G.extendField E)) (j : H.Hom (G.extendField E)), BorelData p i j

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]
    [FiniteDimensional K E] [IsGalois K E]

namespace SplitBorel

theorem resolution (h : SmoothConnected G) (d : SplitBorel p G E) :
    Resolution E (E ⊗[K] Coord p G) := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective p
  let := coord_reduced p G
  let := galois_reduced (K := K) (A := Coord p G) E
  obtain ⟨B,C,_,_,_,_,H,N,i,j,b⟩ := d
  exact Resolution.reindex scalarEquiv (b.resolution (h.extend E))

theorem domain (h : SmoothConnected G) (d : SplitBorel p G E) :
    IsDomain (L ⊗[K] Coord p G) := by
  let := (d.resolution h).geometric L
  let e := Algebra.TensorProduct.cancelBaseChange K E L L (Coord p G)
  exact Function.Injective.isDomain e.symm e.symm.injective

variable [IsIntegrallyClosed (Coord p (G.extendField L))]

theorem normal (h : SmoothConnected G) (d : SplitBorel p G E) :
    IsIntegrallyClosed (L ⊗[K] Coord p G) := by
  let := d.domain (L := L) h
  let e := scalarEquiv (p := p) (G := G) (L := L)
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

include L in
theorem springer (h : SmoothConnected G) (d : SplitBorel p G E) : Springer K (Coord p G) := by
  let := d.normal (L := L) h
  exact (d.resolution h).tower (L := L)

end SplitBorel
end PhaseTwo.ManuscriptPicard.Unipotent
