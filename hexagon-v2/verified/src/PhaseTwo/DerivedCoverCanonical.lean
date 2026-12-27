import PhaseTwo.DerivedCoverAbsolute

/-!
# An arbitrary cover of the derived subgroup scheme and its kernel
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

open CharTwo.PhaseTwo.AC

theorem kernel_ideal_le (π : Y.Hom G) (ρ : G.Hom Z) :
    Ideal.map (ρ.comp π).pull Z.m ≤ Ideal.map π.pull G.m := by
  refine Ideal.map_le_iff_le_comap.mpr fun _ ha => ?_
  exact Ideal.mem_map_of_mem π.pull ((ρ.counit _).trans ha)

theorem kernel_ideal (π : Y.Hom G) (e : G.Isomorphism Z) :
    Ideal.map (e.hom.comp π).pull Z.m = Ideal.map π.pull G.m := by
  refine le_antisymm (kernel_ideal_le π e.hom) ?_
  have h := kernel_ideal_le (e.hom.comp π) e.inv
  have h' : e.inv.comp (e.hom.comp π) = π := by
    change (e.inv.comp e.hom).comp π = _
    rw [e.left]
    rfl
  rw [h'] at h
  exact h

namespace SchemeCover
variable [CharP K 2] [Algebra.FiniteType K A]

section Closed
variable [IsAlgClosed K] [Algebra.FiniteType K B]

theorem represents_over {π : Y.Hom Z} (h : SchemeCover π) (red : G.Reductive)
    (e : (Hull.scheme (_root_.commutator (G.Point K))).Isomorphism Z)
    {F : G.Flag} (d : F.Data) : Nonempty (RepresentsKernel d (isoKernel π)) := by
  change Nonempty (RepresentsKernel d (B ⧸ Ideal.map π.pull Z.m))
  rw [← kernel_ideal π (reverse e)]
  exact (h.target (reverse e)).represents red d

theorem commutator_represents (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) {F : G.Flag} (d : F.Data) :
    Nonempty (RepresentsKernel d (isoKernel π)) := by
  obtain ⟨e,_⟩ := hull_iso red
  exact h.represents_over red e d

theorem commutator_etale_iff (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) {F : G.Flag} (d : F.Data) :
    Etale.Certificate π.pull ↔ EtaleDerivedCover d := by
  let := Commutator.finite red
  obtain ⟨p⟩ := h.commutator_represents red d
  exact (etale_iff_kernel h.isogeny).trans p.etale_iff.symm

end Closed

variable {L R : Type} [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]
    [CommRing R] [Algebra L R] [Algebra.FiniteType L R] {X : AffineGroup L R}

theorem extension_represents (red : G.Reductive) {π : X.Hom ((Commutator.group red).extendField L)}
    (h : SchemeCover π) {F : (G.extendField L).Flag} (d : F.Data) :
    Nonempty (RepresentsKernel d (isoKernel π)) := by
  obtain ⟨e,_⟩ := Commutator.geometric L red
  exact h.represents_over (red.extendField L) e d

theorem extension_etale_iff (red : G.Reductive) {π : X.Hom ((Commutator.group red).extendField L)}
    (h : SchemeCover π) {F : (G.extendField L).Flag} (d : F.Data) :
    Etale.Certificate π.pull ↔ EtaleDerivedCover d := by
  let := Commutator.finite red
  obtain ⟨p⟩ := h.extension_represents red d
  exact (etale_iff_kernel h.isogeny).trans p.etale_iff.symm

end SchemeCover
end
end PhaseTwo.DerivedCover

