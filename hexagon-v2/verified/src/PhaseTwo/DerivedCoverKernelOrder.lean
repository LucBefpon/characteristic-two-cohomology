import PhaseTwo.DerivedCoverSchemeKernel

/-!
# The scheme order of the covering kernel over the original field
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
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

namespace SchemeCover

section
variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]

theorem ground_kernel_coordinates (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField L))
    {F : (G.extendField L).Flag} (d : F.Data) :
    Nonempty ((L ⊗[K] isoKernel π) ≃ₐ[L] KernelAlgebra d) := by
  obtain ⟨u⟩ := SchemeKernel.kernel_coordinates L π
  obtain ⟨v⟩ := h.ground_kernel red hs d
  exact ⟨u.trans v⟩

theorem kernel_order (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField L))
    {F : (G.extendField L).Flag} (d : F.Data) :
    Module.finrank K (isoKernel π) = Nat.card (KernelChars d) := by
  obtain ⟨u⟩ := h.ground_kernel_coordinates red hs d
  have hr := u.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange] at hr
  exact hr.trans (Module.finrank_eq_nat_card_basis (AddMonoidAlgebra.basis (KernelChars d) L))

end

/-- Order is the dimension of the coordinate ring, retaining any nonreduced part. -/
theorem etale_iff_odd_order (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField (AlgebraicClosure K))) :
    Etale.Certificate π.pull ↔ Odd (Module.finrank K (isoKernel π)) := by
  let L := AlgebraicClosure K
  have redL := red.extendField L
  obtain ⟨F⟩ := flag_existence L _ redL
  obtain ⟨d⟩ := F.data_exists redL
  obtain ⟨rank,_⟩ := root_structure L _ redL F d
  rw [h.kernel_order red hs d,h.ground_etale_iff red hs d,etale_iff_odd rank.support]

end SchemeCover
end
end PhaseTwo.DerivedCover

