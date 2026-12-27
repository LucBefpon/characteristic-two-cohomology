import PhaseTwo.GroundFiltrationSplit
import PhaseTwo.GroundFiltrationHeight
import PhaseTwo.GroundFiltrationComparison

/-! # Descent of the rational layers of a finite geometric good filtration -/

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


open HeightField HeightKernel ABDegree
variable [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {P Q : Submodule K R} {U : Submodule L (Untwist L S)}

theorem layer_split (red : G.Reductive) (hs : Matches F σ)
    (h : FiniteGood d p.ordinary.rep U
      ((G.extendField L).separating_of_smooth (red.extendField L).smooth)) {m : ℤ}
    (hp : Untwist.sub (extendSpace p.scalar P) = U ⊓ d.W p.ordinary.rep (m-1))
    (hq : Untwist.sub (extendSpace p.scalar Q) = U ⊓ d.W p.ordinary.rep m)
    (hle : P ≤ Q) (a : Pair X.rep P Q) :
    Nonempty (Split d a.layer m (fun μ =>
      if d.height μ = m then HeightKernel.multiplicity d p.ordinary.rep U μ else 0)) := by
  obtain ⟨b,hb,hc⟩ := quotient_data (red.extendField L) hp hq h
  obtain ⟨f⟩ := compare_piece p (P := P) (Q := Q) rfl rfl hle
  have hr := (f.form a b).split hs red hb
  rwa [funext hc] at hr

end
end PhaseTwo.GroundFiltration
