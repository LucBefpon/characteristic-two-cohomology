import PhaseTwo.DerivedCoverTorus

/-!
# Existence of the simply connected central cover with its coroot basis
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

variable {B : Type} [CommRing B] [Algebra K B] {Y : AffineGroup K B}
  {π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

open _root_.PhaseTwo.Rep

variable [IsAlgClosed K]

/-- A maximal torus identified over the derived subgroup with the product
of the simple coroots. -/
structure Based (d : F.Data) (π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))) where
  T : Y.Torus (Fintype.card (Node d))
  maximal : T.Maximal
  over : ∀ t, (Hull.incl _).point (π.point (T.τ t)) =
    scTorusMap d K (t ∘ Fintype.equivFin (Node d))

variable [CharP K 2] [Algebra.FiniteType K A]

theorem exists_based (red : G.Reductive) (d : F.Data) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))),
      SchemeCover π ∧ Nonempty (Based d π) := by
  let := red.domain
  let := red.normal
  obtain ⟨q⟩ := Principal.exists_of_reductive red d
  obtain ⟨D,h⟩ := q.realize red
  let := D.finiteType
  have hd := derived_reductive red
  have hy := D.reductive hd q.nofinite h.onto
  have hp := D.isogeny hd q.nofinite h.onto
  obtain ⟨T,ht⟩ := q.torus_realization red h hp
  have hm : T.Maximal := maximal_of_lift red d hy hp T ht
  exact ⟨D.ring,inferInstance,inferInstance,inferInstance,D.group,D.morph,
    ⟨hy,hp,simply_of_lift red d hy hp T hm ht⟩,⟨T,hm,ht⟩⟩

end
end PhaseTwo.DerivedCover

