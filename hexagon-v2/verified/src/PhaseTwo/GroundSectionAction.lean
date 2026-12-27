import PhaseTwo.GroundSectionEquiv
import CharTwo.BarGradedAction
import CharTwo.DerivedNaturality

/-! # The actual rational action of the twisted group on the descended algebra -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

def read (d : F.Data) (i : d.Λ) : Cartan d →ₗ[K] Relative.Twist K A :=
  ((family d).space i).subtype.comp ((family d).component i)

theorem read_apply (i : d.Λ) (z : Cartan d) : read d i z = z.val.coeff i := rfl

def Translates (d : F.Data) (Z : G.frobeniusTwist.AlgebraAction (Cartan d)) : Prop :=
  ∀ i : d.Λ, Z.rep.Intertwines G.frobeniusTwist.leftRegular.rep (read d i)

theorem translates_unique {Z W : G.frobeniusTwist.AlgebraAction (Cartan d)}
    (h : Translates d Z) (k : Translates d W) : Z = W := by
  apply AlgebraAction.equal_of_coaction
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  let v := Dual.ofLin G.frobeniusTwist u
  change read d i (Z.rep.action v z) = read d i (W.rep.action v z)
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp (h i) v z).symm.trans
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp (k i) v z)

namespace Normalization
variable {p : Model d X Y e} (N : Normalization p) [Algebra.FiniteType K A] (s : G.Smooth)

def action : G.frobeniusTwist.AlgebraAction (Cartan d) := X.alongEquiv (N.equiv s).symm

theorem rational : RationalIso X (N.action s) (N.equiv s) :=
  ⟨AlgebraAction.Equivariant.reverse (e := (N.equiv s).symm) (X.alongEquiv_equivariant (N.equiv s).symm),
    X.alongEquiv_equivariant (N.equiv s).symm⟩

theorem translates : Translates d (N.action s) := by
  intro i
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v z
  obtain ⟨x,rfl⟩ := (N.equiv s).surjective z
  change G.frobeniusTwist.leftRegular.rep.action v (N.entry i x) =
    read d i ((N.action s).rep.action v (N.equiv s x))
  rw [show (N.action s).rep.action v (N.equiv s x) =
    N.equiv s (X.rep.action v x) from AlgebraAction.Equivariant.on_rep (N.rational s).forward v x]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (N.entry_intertwines i) v x

end Normalization
end
end PhaseTwo.GroundSection
