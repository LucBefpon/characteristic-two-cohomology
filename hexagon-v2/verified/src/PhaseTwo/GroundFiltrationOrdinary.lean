import PhaseTwo.GroundFiltrationKnown

/-! # The height cuts on an algebra representation over the ground field -/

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


theorem cut_descent (red : G.Reductive) (hs : Matches F σ)
    (A₀ : G.AlgebraAction R) (he : ∀ x, Y.ρ (i x) = p.scalar.coactionMap A (A₀.ρ x))
    {W : (G.extendField L).AlgebraAction (Untwist L S)} (hw : p.ordinary = W)
    {c : F.P → ℕ} (h : Known (red.extendField L) d W.rep U c)
    (ht : Untwist.sub (extendSpace p.scalar T) = U) :
    Refined d X.rep T (fun m => T ⊓ (half (height red A₀)).space m) c := by
  subst W
  rw [← funext h.count]
  apply finite_descent p red hs h.good ht
  intro m
  rw [extend_inter,Geometric.ordinary,d.untwist_height,half_space,
    height_scalar p.scalar he red,height_closed (red.extendField L) Y d,← ht]
  exact Submodule.ext fun x => Iff.rfl

end
end PhaseTwo.GroundFiltration
