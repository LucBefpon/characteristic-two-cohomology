import PhaseTwo.CharacterStarScalar
import PhaseTwo.FrobeniusActionStable

/-! # Characters realized by stable subspaces of a common ground representation -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000

section
variable {K A M E L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {V : H.frobeniusTwist.Representation M} {P : Submodule K M}
    {F : ((H.extendField E).extendField L).Flag}

structure Realizes (V : H.frobeniusTwist.Representation M) (P : Submodule K M)
    (F : ((H.extendField E).extendField L).Flag) (c : AddMonoidAlgebra ℤ F.P) : Prop where
  stable : V.CoeffStable P
  coeff : ∀ a, c.coeff a = (Module.finrank L (eigenspace V P F a) : ℤ)

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] (red : H.Reductive)
    {c : AddMonoidAlgebra ℤ F.P} (u : Realizes V P F c)
include u

theorem Realizes.star (σ : L ≃ₐ[K] L) (a : F.P) :
    c.coeff (CartanStar.based red F σ a) = c.coeff a := by
  rw [u.coeff,u.coeff,Module.finrank,Module.finrank,star_rank V P F red u.stable]

variable {D : Type} [Field D] [Algebra K D] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag}
    {c' : AddMonoidAlgebra ℤ F'.P}

theorem Realizes.compare (v : Realizes V P F' c') (a : F'.P) :
    c.coeff (CartanStar.compareWeights red F F' a) = c'.coeff a := by
  rw [u.coeff,v.coeff,Module.finrank,Module.finrank,compare_rank V P F red u.stable]

end
section
variable {K A R S E L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {H : AffineGroup K A} [Field E] [Algebra K E] [CharP E 2]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra E S]
    [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {X : H.frobeniusTwist.AlgebraAction R} {Y : (H.extendField E).frobeniusTwist.AlgebraAction S}
    {e : R →+* S} (r : H.Smooth) (h : Scalar.Extends K E e)
    (he : ∀ x, Y.ρ (e x) = FrobeniusAction.change (G := H) r h (X.ρ x))

def comparison : Isotypic.Change (baseIso (G := H) E r) X.rep Y.rep where
  e := h.equiv.toLinearEquiv
  lifts := by
    intro u x
    change Y.rep.action _ (h.equiv _) = h.equiv _
    rw [h.equiv_tmul,h.equiv_tmul,one_smul,one_smul]
    exact FrobeniusAction.upper_action r h he u x

variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

include he hs in
theorem realize {P : Submodule K R} {Q : Submodule E S}
    (hp : X.rep.CoeffStable P) (hq : extendSpace h P = Q) (hf : Module.Finite E Q) :
    Realizes X.rep P F (GroundCharacter.characterOf ρ Y Q hf) :=
  ⟨hp,coefficient (comparison r h he) (P := P) hq hs hf⟩

end
end
end PhaseTwo.CharacterStar
