import Char2AtlasRingedMap
import Char2AtlasReducedSections

/-! Work with the atlas quotient sheaf itself.  Off its closed support
all fibres are zero.  The section extension across the complement uses
local lifts and never assumes surjectivity on sections. -/
namespace FrobBridge.Closed
open TopologicalSpace Char2Atlas Char2Atlas.Reduced
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z W : Set Y}
    {U V D : Opens Y}

theorem ext_on (hz : IsClosed Z) {s t : Sections L Z U}
    (h : ∀ x : U, x.val ∈ Z → s.val x = t.val x) : s = t := by
  apply Reduced.ext
  intro x
  by_cases hx : x.val ∈ Z
  · exact h x hx
  · exact (off hz hx).elim _ _

/-- Extend by zero (and restrict) whenever the new open meets the
support only inside the original open. -/
def extend (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (hz : IsClosed Z)
    (h : ∀ y ∈ V, y ∈ Z → y ∈ U) : Sections L Z U →+* Sections L Z V := by
  classical
  let val (s : Sections L Z U) (x : V) : Fibre L Z x.val :=
    if hx : x.val ∈ Z then s.val ⟨x.val,h _ x.property hx⟩ else 0
  have get (s : Sections L Z U) (x : V) (hx : x.val ∈ Z) :
      val s x = s.val ⟨x.val,h _ x.property hx⟩ := dite_eq_left hx
  have lift (s : Sections L Z U) : Liftable (val s) := by
    intro y hy
    by_cases hx : y ∈ Z
    · obtain ⟨B,hb,i,t,ht⟩ := s.property y (h _ hy hx)
      refine ⟨B ⊓ V,⟨hb,hy⟩,inf_le_right,restrict inf_le_left t,fun z hz' => ?_⟩
      by_cases k : z ∈ Z
      · exact (get s _ k).trans (ht z hz'.1)
      · exact (off hz k).elim _ _
    · let B : Opens Y := ⟨Zᶜ,hz.isOpen_compl⟩
      exact ⟨B ⊓ V,⟨hx,hy⟩,inf_le_right,0,fun _ hk => (off hz hk.1).elim _ _⟩
  exact {
    toFun s := ⟨val s, lift s⟩
    map_zero' := ext_on hz fun x hx => get 0 x hx
    map_one' := ext_on hz fun x hx => get 1 x hx
    map_add' s t := ext_on hz fun x hx => (get _ x hx).trans
      (congrArg₂ (· + ·) (get s x hx).symm (get t x hx).symm)
    map_mul' s t := ext_on hz fun x hx => (get _ x hx).trans
      (congrArg₂ (· * ·) (get s x hx).symm (get t x hx).symm) }

theorem extend_at (hz : IsClosed Z) (h : ∀ y ∈ V, y ∈ Z → y ∈ U)
    (s : Sections L Z U) (x : V) (hx : x.val ∈ Z) :
    (extend L hz h s).val x = s.val ⟨x.val,h _ x.property hx⟩ := by
  classical
  exact dite_eq_left hx

theorem extend_restrict (hz : IsClosed Z) (i : U ≤ V)
    (h : ∀ y ∈ V, y ∈ Z → y ∈ U) (s : Sections L Z U) :
    res L Z i (extend L hz h s) = s :=
  ext_on hz fun x hx => extend_at hz h s (Opens.inclusion i x) hx

theorem restrict_extend (hz : IsClosed Z) (i : U ≤ V)
    (h : ∀ y ∈ V, y ∈ Z → y ∈ U) (s : Sections L Z V) :
    extend L hz h (res L Z i s) = s := ext_on hz fun x hx => extend_at hz h _ x hx

/-- Largest ambient open cutting out the given subspace open. -/
def ambient (hz : IsClosed Z) (A : Opens Z) : Opens Y where
  carrier := {y | ∀ hy : y ∈ Z, (⟨y,hy⟩ : Z) ∈ A}
  is_open' := by
    have he : {y | ∀ hy : y ∈ Z, (⟨y,hy⟩ : Z) ∈ A} =
        (Subtype.val '' (A : Set Z)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro h ⟨x,hx,rfl⟩
        exact hx (h x.property)
      · intro h hy
        exact Classical.byContradiction fun k => h ⟨⟨y,hy⟩,k,rfl⟩
    rw [he]
    exact (hz.isClosedMap_subtype_val _ A.isOpen.isClosed_compl).isOpen_compl

theorem ambient_mono (hz : IsClosed Z) {A B : Opens Z} (i : A ≤ B) :
    ambient hz A ≤ ambient hz B := fun _ h k => i (h k)

theorem subset_ambient (hz : IsClosed Z) (U : Opens Y) :
    U ≤ ambient hz (preimage continuous_subtype_val U) := fun _ hy _ => hy

theorem trace (hz : IsClosed Z) (U : Opens Y) :
    ∀ y ∈ ambient hz (preimage continuous_subtype_val U), y ∈ Z → y ∈ U :=
  fun _ h k => h k

#print axioms extend
#print axioms extend_restrict
#print axioms restrict_extend
#print axioms ambient

end
end FrobBridge.Closed
