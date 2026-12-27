import PhaseTwo.UpperFieldFlag
import PhaseTwo.FrobeniusActionScalar
import PhaseTwo.ResidualFinite
import CharTwo.Untwist

/-!
# Comparing the geometric group and the scalar extension of its relative twist

The linear structures differ by the absolute field Frobenius. The
geometric group map itself is the scalar extension of relative Frobenius.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]

theorem tuple_frob [IsAlgClosed K] (t : TorusPoints K r) :
    tuple (frobeniusEquiv K 2) t = t * t := by
  funext i
  exact Units.ext (pow_two (t i : K))

theorem tuple_squared (t : TorusPoints L r) : ∃ s, s * s = t := by
  obtain ⟨s,rfl⟩ := (tuple (frobeniusEquiv L 2)).surjective t
  exact ⟨s,(tuple_frob s).symm⟩

def frobTransport (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] :
    Transport (frobeniusEquiv L 2) (G.extendField L) (G.frobeniusTwist.extendField L) := by
  let f := G.relativeFrobenius.scalarExtension L
  have hi := FrobeniusAction.scalar_injective L _ (G.relativeFrobenius_injective red.smooth)
  have hr : f.pull.range = squares L (L ⊗[K] A) :=
    (FrobeniusAction.scalar_image L G).symm.trans (G.extendField L).relativeFrobenius_range
  have hs : Local.Squares f.pull.toRingHom := by
    intro a
    change a ^ 2 ∈ f.pull.range
    rw [hr]
    exact sq_mem L a
  refine ⟨MulEquiv.ofBijective f.point (Residual.point_bijective hi hs),?_,?_⟩
  · intro b
    obtain ⟨a,ha⟩ := (mem_squares_iff (K := L) (f.pull b)).mp
      (by rw [← hr]; exact ⟨b,rfl⟩)
    refine ⟨a,fun x => ?_⟩
    change x.eval (f.pull b) = x.eval a ^ 2
    rw [← ha,map_pow]
  intro a
  obtain ⟨b,hb⟩ := hs a
  refine ⟨b,fun x => ?_⟩
  change f.pull b = a ^ 2 at hb
  change x.eval (f.pull b) = x.eval a ^ 2
  rw [hb,map_pow]

theorem frob_points (red : G.Reductive) (x : (G.extendField L).Point L) :
    (frobTransport red L).points x = (G.relativeFrobenius.scalarExtension L).point x := rfl

end PhaseTwo.UpperField
