import Char2AtlasOpenSplitting

/-! Matching stalks on the specified open also forces equivariance. -/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K E Y Z ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [TopologicalSpace Z] {L : Y → Subalgebra K E} {M : Z → Subalgebra K E}
    {T : ι → Subalgebra K E} {O : Opens Y} {W : Opens Z}

namespace Identification
variable (o : Identification L M O)

/-- View the identification as mapping directly to the given open. -/
def intoOpen (hw : Set.range o.pt = (W : Set Z)) :
    Identification L (fun z : W => M z.val) O where
  pt x := ⟨o.pt x, (show o.pt x ∈ Set.range o.pt from ⟨x, rfl⟩) |> hw.subset⟩
  emb := Topology.IsOpenEmbedding.of_comp _ W.isOpenEmbedding' o.emb
  rings x := o.rings x

theorem ontoOpen (hw : Set.range o.pt = (W : Set Z)) :
    Function.Surjective (o.intoOpen hw).pt := by
  intro z
  obtain ⟨x, hx⟩ := hw.symm.subset z.property
  exact ⟨x, Subtype.ext hx⟩

variable [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (α : Action X L) (β : Action X M)

def Equivariant : Prop :=
  ∀ (g : G.Point K) (x : O), ∃ y : O, α.move g x.val = y.val ∧ o.pt y = β.move g (o.pt x)

theorem equivariant [∀ y, IsLocalRing (L y)] [PreirreducibleSpace Y]
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hw : Set.range o.pt = (W : Set Z)) (hs : β.Invariant ⊤ (W : Set Z)) :
    o.Equivariant α β := by
  intro g x
  have hx := hw.subset (show o.pt x ∈ Set.range o.pt from ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hw.symm.subset (hs g (Subgroup.mem_top _) hx)
  have eq : L (α.move g x.val) = L y.val := by
    rw [o.rings y, hy]
    ext z
    rw [← α.regular_iff, ← β.regular_iff, o.rings x]
  have hz : Center L (L y.val).val.toRingHom (RingHom.id E) (α.move g x.val) := by
    rw [← eq]
    exact Center.self _ _
  exact ⟨y, sep.unique_center cover Subtype.val_injective hz (Center.self L y.val), hy⟩

theorem Equivariant.invariant {o : Identification L M O} {α : Action X L}
    {β : Action X M} (h : o.Equivariant α β) : α.Invariant ⊤ (O : Set Y) := by
  intro g _ x hx
  obtain ⟨y, hy, _⟩ := h g ⟨x, hx⟩
  exact hy.symm ▸ y.property

end Identification
end
end Char2Atlas
