import PhaseTwo.UpperFieldPull

/-! # Transfer of a chosen ground presentation -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {d : F.Data} {X : G.frobeniusTwist.AlgebraAction R}
    {J : Increasing K R} {D Z : ℕ → Submodule K R}
open HeightField AddMonoidAlgebra
variable {S : Type} [CommRing S] [Algebra K S]
    {Y : G.frobeniusTwist.AlgebraAction S} {I : Increasing K S}
    {D' Z' : ℕ → Submodule K S} {g : R ≃ₐ[K] S}
    (r : Presentation v d Y I D' Z') (hg : RationalIso X Y g)

def coupled (s : Split r) (t : Presentation v d X J D Z)
    (he : ∀ x, t.coords x = r.coords (iso v hg x)) : Split t where
  equiv := (iso v hg).trans s.equiv
  support x i := (s.support (iso v hg x) i).trans
    (Iff.of_eq (congrArg (fun y : AddMonoidAlgebra L d.Λ => y.coeff i = 0) (he x).symm))

end PhaseTwo.UpperField
