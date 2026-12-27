import Char2AtlasComparison

/-! The restriction to an invariant open preserves the closed subsets and
prime divisors of the open in their own right. -/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K E Y A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {W : Opens Y} {Z : Set W}

def ambientClosure {W : Opens Y} (Z : Set W) : Set Y :=
  closure ((Subtype.val : W → Y) '' Z)

theorem mem_ambientClosure (hc : IsClosed Z) (x : W) :
    x.val ∈ ambientClosure Z ↔ x ∈ Z := by
  change x ∈ (Subtype.val : W → Y) ⁻¹' closure (Subtype.val '' Z) ↔ _
  rw [← W.isOpenEmbedding'.isEmbedding.closure_eq_preimage_closure_image Z, hc.closure_eq]

theorem PrimeDivisor.ambient [PreirreducibleSpace Y] (hz : PrimeDivisor Z) :
    PrimeDivisor (ambientClosure Z) := by
  obtain ⟨x, hx⟩ := hz.irreducible.nonempty
  have hne : (W : Set Y).Nonempty := ⟨x.val, x.property⟩
  have hd := (preirreducibleSpace_iff_open_dense Y).mp inferInstance W.isOpen hne
  refine ⟨isClosed_closure,
    (hz.irreducible.image _ continuous_subtype_val.continuousOn).closure, ?_, ?_⟩
  · intro h
    apply hz.proper
    exact Set.eq_univ_of_forall fun a => (mem_ambientClosure hz.closed a).mp
      (h.symm ▸ Set.mem_univ a.val)
  · intro V hc hi hle hn
    let f : W → Y := Subtype.val
    have hV : Z ⊆ f ⁻¹' V := fun a ha => hle ((mem_ambientClosure hz.closed a).mpr ha)
    have hp : f ⁻¹' V ≠ Set.univ := by
      intro hall
      have hWV : (W : Set Y) ⊆ V := fun y hy =>
        (show (⟨y, hy⟩ : W) ∈ f ⁻¹' V from hall.symm ▸ Set.mem_univ _)
      exact hn (Set.eq_univ_of_forall fun y => closure_minimal hWV hc (hd y))
    have h' : f ⁻¹' V ⊆ Z := hz.maximal _ (hc.preimage continuous_subtype_val)
      (hi.preimage W.isOpenEmbedding' ⟨x.val, hV hx, x, rfl⟩) hV hp
    refine (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 W.isOpen
      ⟨x.val, hV hx, x.property⟩).trans (closure_mono ?_)
    rintro y ⟨hy, hw⟩
    exact ⟨⟨y, hw⟩, h' hy, rfl⟩

variable [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

namespace Action
variable (α : Action X L)

def onOpen (h : α.Invariant ⊤ (W : Set Y)) : Action X (fun x : W => L x.val) where
  move g x := ⟨α.move g x.val, h g (Subgroup.mem_top _) x.property⟩
  cont g := ((α.cont g).comp continuous_subtype_val).subtype_mk _
  one x := Subtype.ext (α.one x.val)
  mul g k x := Subtype.ext (α.mul g k x.val)
  pull g x := α.pull g x.val

theorem ambient_invariant (h : α.Invariant ⊤ (W : Set Y)) {H : Subgroup (G.Point K)}
    (hz : (α.onOpen h).Invariant H Z) : α.Invariant H (ambientClosure Z) := by
  intro g hg
  apply Set.MapsTo.closure _ (α.cont g)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hz g hg hx, rfl⟩

end Action
end
end Char2Atlas
