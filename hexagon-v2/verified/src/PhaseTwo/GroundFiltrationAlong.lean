import PhaseTwo.GroundFiltrationDescent
import PhaseTwo.FrobeniusActionTower
import PhaseTwo.HeightKernelUntwist

/-! # The descent comparison for actions restricted along a group homomorphism -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open UpperField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S}
open HeightField HeightKernel ABDegree CharTwo.Symbol
variable [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {T : Submodule K R} {D : ℤ → Submodule K R} {U : Submodule L (Untwist L S)}
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K B} (redH : H.Reductive) (ι : H.Hom G)
    {P : (H.extendField L).Flag} {b : P.Data} {τ : (splitTorus K P.rank).Hom H.frobeniusTwist}


def along : Geometric (X.alongHom ι.frobeniusTwist) (Y.alongHom (ι.scalarExtension L)) i where
  scalar := p.scalar
  action := p.action.alongHom (ι.frobeniusTwist.scalarExtension L)
  coaction := along_scalar p.scalar p.coaction _
  points g x := by
    rw [HeightKernel.along_act,HeightKernel.along_act,← p.points]
    change p.action.act (((ι.frobeniusTwist.scalarExtension L).comp
      (H.relativeFrobenius.scalarExtension L)).point g) x = _
    rw [← FrobeniusAction.scalar_comp,ι.frobeniusTwist_comp_relativeFrobenius,
      FrobeniusAction.scalar_comp]
    rfl
  smooth := (redH.extendField L).smooth
  factors := HeightKernel.along_factor _ p.factors

theorem along_ordinary :
    (along p redH ι).ordinary = p.ordinary.alongHom (ι.scalarExtension L) :=
  (untwist_along (redH.extendField L) p.smooth (ι.scalarExtension L) p.factors).symm

theorem along_descent (hs : Matches P τ) {c : P.P → ℕ}
    (h : FiniteGood b (p.ordinary.alongHom (ι.scalarExtension L)).rep U
      ((H.extendField L).separating_of_smooth (redH.extendField L).smooth))
    (hc : ∀ μ, HeightKernel.multiplicity b (p.ordinary.alongHom (ι.scalarExtension L)).rep U μ = c μ)
    (ht : Untwist.sub (extendSpace p.scalar T) = U)
    (hd : ∀ m, Untwist.sub (extendSpace p.scalar (D m)) =
      U ⊓ b.W (p.ordinary.alongHom (ι.scalarExtension L)).rep m) :
    Refined b (X.alongHom ι.frobeniusTwist).rep T D c := by
  rw [← funext hc,← along_ordinary p redH ι]
  rw [← along_ordinary p redH ι] at h hd
  exact finite_descent (along p redH ι) redH hs h ht hd

end
end PhaseTwo.GroundFiltration
