import PhaseTwo.CoverUnique
import PhaseTwo.DerivedCoverIdentification

/-!
# Actual simply connected covers and the étale condition of Theorem D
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

open _root_.PhaseTwo.Rep

/-- The derived group has a simply connected central cover. Its kernel
agrees as a scheme with the root-datum kernel, and its étaleness is
precisely the corresponding root-datum predicate. -/
theorem exists_cover (red : G.Reductive) (d : F.Data) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))),
      SchemeCover π ∧ Nonempty (RepresentsKernel d (isoKernel π)) ∧
        (Etale.Certificate π.pull ↔ EtaleDerivedCover d) := by
  obtain ⟨B,_,_,_,Y,π,h,⟨q⟩⟩ := exists_based red d
  let p := q.representation h
  exact ⟨B,inferInstance,inferInstance,inferInstance,Y,π,h,⟨p⟩,
    (etale_iff_kernel h.isogeny).trans p.etale_iff.symm⟩

namespace SchemeCover
variable [Algebra.FiniteType K B]

/-- Every simply connected cover of the derived group has the same
maximal torus with its simple-coroot coordinates above the ambient flag. -/
theorem based (h : SchemeCover π) (red : G.Reductive) (d : F.Data) :
    Nonempty (Based d π) := by
  obtain ⟨C,_,_,_,Z,ρ,hρ,⟨q⟩⟩ := exists_based red d
  obtain ⟨e,he⟩ := Cover.compare hρ h
  let f := e.hom.point.comp q.T.τ
  have hr : Torus.LaurentFamily f := fun a => q.T.regular (e.hom.pull a)
  have hc (i : Fin (Fintype.card (Node d))) :
      ∃ a : B, ∀ t, (f t).eval a = (t i : K) := by
    obtain ⟨b,hb⟩ := q.T.coordinates i
    refine ⟨e.inv.pull b,fun t => ?_⟩
    change ((e.inv.comp e.hom).point (q.T.τ t)).eval b = _
    rw [e.left]
    exact hb t
  let U := Torus.ofCoordinates f hr hc
  have ht (t) : (Hull.incl _).point (π.point (U.τ t)) =
      scTorusMap d K (t ∘ Fintype.equivFin (Node d)) := by
    change (Hull.incl _).point ((π.comp e.hom).point (q.T.τ t)) = _
    rw [he,q.over]
  exact ⟨U,maximal_of_lift red d h.reductive h.isogeny U ht,ht⟩

theorem represents (h : SchemeCover π) (red : G.Reductive) (d : F.Data) :
    Nonempty (RepresentsKernel d (isoKernel π)) := by
  obtain ⟨q⟩ := h.based red d
  exact ⟨q.representation h⟩

theorem kernel_coordinates (h : SchemeCover π) (red : G.Reductive) (d : F.Data) :
    Nonempty (isoKernel π ≃ₐ[K] KernelAlgebra d) := by
  obtain ⟨p⟩ := h.represents red d
  exact p.unique (kernelRepresentation d)

theorem etale_iff (h : SchemeCover π) (red : G.Reductive) (d : F.Data) :
    Etale.Certificate π.pull ↔ EtaleDerivedCover d := by
  obtain ⟨p⟩ := h.represents red d
  exact (etale_iff_kernel h.isogeny).trans p.etale_iff.symm

end SchemeCover
end
end PhaseTwo.DerivedCover

