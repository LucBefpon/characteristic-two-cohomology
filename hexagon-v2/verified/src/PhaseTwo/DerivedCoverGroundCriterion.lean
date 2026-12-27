import PhaseTwo.DerivedCoverCanonical

/-!
# The étaleness test on a given ground-field central cover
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

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsAlgClosed L] [CharP L 2] in
theorem SchemeCover.extend {π : Y.Hom G} (h : SchemeCover π)
    (hs : SimplyConnected (Y.extendField L)) : SchemeCover (π.scalarExtension L) :=
  ⟨h.reductive.extendField L,(centralIsogeny_extension_iff L π).mpr h.isogeny,hs⟩

theorem SchemeCover.ground_etale_iff (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField L))
    {F : (G.extendField L).Flag} (d : F.Data) :
    Etale.Certificate π.pull ↔ EtaleDerivedCover d := by
  let := Commutator.finite red
  exact (etale_isogeny_extension_iff L π).symm.trans ((h.extend hs).extension_etale_iff red d)

theorem SchemeCover.ground_kernel (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField L))
    {F : (G.extendField L).Flag} (d : F.Data) :
    Nonempty (isoKernel (π.scalarExtension L) ≃ₐ[L] KernelAlgebra d) := by
  obtain ⟨q⟩ := (h.extend hs).extension_represents red d
  exact q.unique (kernelRepresentation d)

end
end PhaseTwo.DerivedCover

