import PhaseTwo.OrbitGroundFaceRetraction

/-! # The same graded section works for any action with the same ambient commutant -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)


namespace Retraction

def adjust {A' : Type} [CommRing A'] [Algebra K A'] {G' : AffineGroup K A'}
    (X' : G'.AlgebraAction R) (Y' : G'.AlgebraAction S)
    (hf : X'.Equivariant Y' f) (he : endomorphisms X U = endomorphisms X' U) :
    Retraction X' Y' U V D F f := by
  let q : Strict X' Y' U V f := ⟨b.strict.onto,hf,b.strict.grade⟩
  refine ⟨q,b.lift,q.of_commutant b.sectionLaw.right ?_,?_,b.degree,b.onto⟩
  · rw [← he]
    exact b.strict.commutant b.sectionLaw
  intro v hv
  apply b.unique
  apply b.strict.of_commutant hv.right
  rw [he]
  exact q.commutant hv

end Retraction

end
end PhaseTwo.OrbitGroundFace
