import PhaseTwo.ManuscriptPicardFrames
import PhaseTwo.ManuscriptPicardInvariant

/-!
# Picard descent for a finite action with a Springer presentation

The separation of the three inputs is useful over imperfect fields.
The Springer presentation is used over a Galois splitting field.
The diagonalization of the kernel and the conjugation paths can be
checked over an algebraic closure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

def Springer (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsGalois K E)
    (_ : IsDomain (E ⊗[K] A)) (_ : IsNoetherianRing (E ⊗[K] A))
    (_ : IsIntegrallyClosed (E ⊗[K] A))
    (S D : Type) (_ : CommRing S) (_ : Algebra E S) (_ : IsDomain S)
    (_ : IsIntegrallyClosed S) (_ : CommRing D) (_ : Algebra E D) (_ : IsDomain D)
    (p : E ⊗[K] A →ₐ[E] S) (l r : S →ₐ[E] D),
    Function.Injective p ∧ Covers p.toRingHom ∧
      GenericTransitive p l r ∧ Nonempty (Presentation p l r)

theorem Springer.units (h : Springer K A) (e : A →ₐ[K] K) : ScalarUnits K A := by
  obtain ⟨E,_,_,_,_,_,_,S,D,_,_,_,_,_,_,_,p,l,r,hp,_,_,⟨d⟩⟩ := h
  exact ScalarUnits.descend (L := E) e (fun _ ha => d.toDilation.constant hp ha)

omit [Algebra K R] in
theorem Springer.trivial {F : Type} [Field F] [Algebra R F] [IsFractionRing R F]
    {I J : Submodule R F} (hs : Springer K A) (e : A →ₐ[K] K) (f : R →+* A)
    (h : I*J = 1) : ∃ (u : I → A) (v : J → A), ∀ i j, f (pair h i j) = u i * v j := by
  obtain ⟨E,_,_,_,_,_,_,S,D,_,_,_,_,_,_,_,p,l,r,hp,hc,ht,⟨d⟩⟩ := hs
  obtain ⟨u,v,he⟩ := d.factors hp (ht.descend hp hc) h ((up (K := K) E).toRingHom.comp f)
  exact galois_factors (L := E) e (fun _ ha => d.toDilation.constant hp ha) h f
    (u := u) (v := v) he

namespace Action

variable [IsDomain R] [IsDomain A] [IsDomain (L ⊗[K] A)]
    [IsDomain (L ⊗[K] R)] [IsIntegrallyClosed (L ⊗[K] R)]
    {M : Action N A} {f : R →ₐ[K] A}

theorem classify (e : A →ₐ[K] K) (hs : Springer K A)
    (h : M.Quotient f) (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free)
    (hd : Diagonal (N.extendField L)) (hm : M.DenseMotions f L) :
    ∃ φ : ClassGroup R ≃* Characters N,
      ∀ x χ, φ x = χ ↔ (grading h e (hs.units e)).Classifies x χ := by
  obtain ⟨m⟩ := hd.mean
  apply Grading.classification _ ((difference ho ht hf).strong m.descend h e (hs.units e))
  intro I J hij
  obtain ⟨u,v,he⟩ := hs.trivial e f.toRingHom hij
  obtain ⟨τ,_,x,y,hxy⟩ := traced hij f.toRingHom he
  obtain ⟨χ,hχ,hχ'⟩ := weights_of_frame (x := x) (y := y) (u := u) (v := v)
    e hm h.1 ho hxy (fun i j => ⟨_,he i j⟩)
  exact ⟨χ,Grading.paired hij u v hχ hχ' he⟩

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
