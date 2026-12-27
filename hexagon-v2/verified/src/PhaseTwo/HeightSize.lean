import PhaseTwo.HeightCartan
import CharTwo.SymbolBiOrderJoint

/-! # Dimensions and scalar comparison on a selected set of labels -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable {L B : Type} [Field L] [Algebra K L] [CommRing B] [Algebra L B]

theorem tensor_inter (L : Type) [Field L] [Algebra K L] (P Q : Submodule K R) :
    (P ⊓ Q).baseChange L = P.baseChange L ⊓ Q.baseChange L := by
  ext z
  rw [ABFamily.piece_iff,Submodule.mem_inf,ABFamily.piece_iff,ABFamily.piece_iff]
  exact ⟨fun h => ⟨fun u => (h u).1,fun u => (h u).2⟩,fun h u => ⟨h.1 u,h.2 u⟩⟩

theorem dimension_transfer (P : Submodule K R) (Q : Submodule L B) [Module.Finite L Q]
    [CharP L 2] [IsAlgClosed L] (e : Untwist L (L ⊗[K] R) ≃ₐ[L] B)
    (he : ∀ z, e z ∈ Q ↔ z ∈ Untwist.sub (P.baseChange L)) :
    Module.Finite K P ∧ Module.finrank K P = Module.finrank L Q := by
  have h : (Untwist.sub (P.baseChange L)).map e.toLinearMap = Q := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [he]
    refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,h⟩
    exact e.injective h ▸ hy
  let j := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (Untwist.sub (P.baseChange L))).trans (LinearEquiv.ofEq _ _ h)
  let := Module.Finite.equiv j.symm
  let := ABDimension.finite_of_untwisted (P.baseChange L)
  let f := LinearEquiv.ofInjective (P.subtype.baseChange L)
    (ABDimension.injective_subtype L P)
  exact ⟨ABDimension.descend_finite (show L ⊗[K] P ≃ₗ[L] P.baseChange L from f),
    (ABDimension.finrank_scalar f).trans
      ((Untwist.finrank (P.baseChange L)).symm.trans j.finrank_eq)⟩

variable [CharP L 2] [IsAlgClosed L] {G : AffineGroup L B} {F : G.Flag}

theorem labels_size (d : F.Data) (fin : d.FiniteSections)
    (e : Untwist L (L ⊗[K] R) ≃ₐ[L] d.Cartan)
    (P : Submodule K R) (s : Finset d.Λ)
    (he : ∀ z, d.sectionEquiv.symm (e z) ∈ d.sectionSupport s ↔
      z ∈ Untwist.sub (P.baseChange L)) :
    Module.Finite K P ∧ Module.finrank K P = ∑ i ∈ s, Module.finrank L (d.nabla i.val) := by
  let := d.sectionSupport_finite fin s
  obtain ⟨h,k⟩ := dimension_transfer P (d.sectionSupport s) (e.trans d.sectionEquiv.symm) he
  exact ⟨h,k.trans (d.sectionSupport_size fin s)⟩

end
end PhaseTwo.CohomologyHeight
