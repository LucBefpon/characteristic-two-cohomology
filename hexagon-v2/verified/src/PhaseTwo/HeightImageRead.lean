import PhaseTwo.HeightImageScalar

/-! # Reading a ground-field symbol in a geometric Cartan presentation -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R C : Type} [CommRing R] [Algebra K R] [CommRing C] [Algebra L C]
    {U : Increasing K R} {V : Increasing L C} {j : R →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}
    (b : Base U V j) (h : ∀ m, (d.heightFiltration X).space m = Untwist.sub (V.space m))
    (E : d.HeightIso X)

/-- The scalar extension followed by untwist is a ring map, defined even
if the ground field itself has no inverse Frobenius. -/
def read : U.Gr →+* d.Cartan :=
  E.equiv.toRingEquiv.toRingHom.comp ((grEquiv h).toRingEquiv.toRingHom.comp
    ((Untwist.of L V.Gr).toRingHom.comp b.theta))

theorem read_injective : Function.Injective (read b h E) :=
  E.equiv.injective.comp ((grEquiv h).injective.comp
    ((Untwist.of L V.Gr).injective.comp b.extends_theta.injective))

theorem read_scalar (c : K) :
    read b h E (algebraMap K U.Gr (c^2)) = algebraMap L d.Cartan (algebraMap K L c) := by
  change E.equiv (grEquiv h (Untwist.of L _ (b.theta (algebraMap K U.Gr (c^2))))) = _
  rw [b.extends_theta.scalar,map_pow,← Untwist.algebraMap_eq,AlgEquiv.commutes,AlgEquiv.commutes]


end
end PhaseTwo.HeightImage
