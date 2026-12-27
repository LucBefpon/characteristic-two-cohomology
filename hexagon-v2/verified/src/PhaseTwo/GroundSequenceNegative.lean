import PhaseTwo.GroundSequenceCut

/-! # The height filtration of an action factored through relative Frobenius starts at zero -/

namespace PhaseTwo.GroundSequence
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
open GroundFiltration UpperField HeightKernel HeightField ABDegree CharTwo.Symbol
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S] {i : R →+* S}
    [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {T : Submodule K R} {U : Submodule L (Untwist L S)}


theorem half_negative (red : G.Reductive) (d : F.Data)
    (A₀ : G.AlgebraAction R) (he : ∀ x, Y.ρ (i x) = p.scalar.coactionMap A (A₀.ρ x)) :
    (half (height red A₀)).space (-1) = ⊥ := by
  let P := (half (height red A₀)).space (-1)
  have h : Untwist.sub (extendSpace p.scalar P) = ⊥ := by
    refine Eq.trans ?_ (GroundFiltration.negative (red.extendField L) d p.ordinary.rep)
    unfold P
    rw [Geometric.ordinary,d.untwist_height,half_space,
      height_scalar p.scalar he red,height_closed (red.extendField L) Y d]
  refine bot_unique (fun x hx => (Submodule.mem_bot K).mpr ?_)
  have ha : Untwist.of L S (i x) ∈ Untwist.sub (extendSpace p.scalar P) :=
    (mem_ground_extend p.scalar P x).mpr hx
  rw [h,Submodule.mem_bot] at ha
  exact p.scalar.injective (((Untwist.of L S).injective (ha.trans (map_zero _).symm)).trans
    (map_zero _).symm)
end
end PhaseTwo.GroundSequence
