import CharTwo.VertexAssociatedSplit
import CharTwo.VertexTransferDomain

/-!
# Two constructions from a filtration comparison

An isomorphism with the Rees quotient of a filtration bounded below
already transfers the domain property. For positively graded rings,
compatibility in natural degrees suffices for the graded transfer.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R}

def concentrated (R : Type) [CommRing R] (q : ℤ) (x : R) : Prop := q = 0 ∨ x = 0

def concentratedGrading (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    Grading (algebraMap K R) (concentrated R) where
  proj q := if q = 0 then AddMonoidHom.id R else 0
  homogeneous q x := by
    by_cases h : q = 0
    · exact Or.inl h
    exact Or.inr (by rw [ite_eq_right h];rfl)
  on_pure := by
    intro q x hx p
    rcases hx with rfl | rfl
    · split <;> rfl
    rw [map_zero,ite_self]
  decompose x := ⟨{0},by rw [Finset.sum_singleton,ite_eq_left rfl];rfl⟩
  multiply := by
    intro p q x y hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact Or.inl (zero_add _)
      · exact Or.inr (mul_zero _)
    exact Or.inr (zero_mul _)
  scalar _ := Or.inl rfl
  positive := fun h hx => hx.resolve_left (ne_of_lt h)

namespace Associated

theorem induced_zero {q : ℤ} {z : J.Gr} {P : ℤ → R → Prop}
    (L : Grading (algebraMap K R) P) (h : q < 0) :
    (∀ m, ∃ x : J.space m, P q x.val ∧ J.term m x = J.component m z) ↔ z = 0 := by
  constructor
  · intro hz
    apply J.component_ext
    intro m
    obtain ⟨x,hx,he⟩ := hz m
    have hn : x = 0 := Subtype.ext (L.positive h hx)
    rw [← he,hn,map_zero,map_zero]
  rintro rfl m
  exact ⟨0,(L.fixed_iff _ _).mp (map_zero _),by rw [map_zero,map_zero]⟩

def of_nat (e : C ≃ₐ[K] J.Gr) (h : J.space (-1) = ⊥)
    (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)
    (hdeg : ∀ (q : ℕ) z, HC q z ↔ ∀ m, ∃ x : J.space m,
      HR q x.val ∧ J.term m x = J.component m (e z)) : Associated K J HC HR where
  equiv := e
  bottom := h
  induced q z := by
    rcases lt_or_ge q 0 with hq | hq
    · rw [induced_zero L hq]
      constructor
      · intro hz
        rw [G.positive hq hz,map_zero]
      intro hz
      have he := e.injective (hz.trans (map_zero _).symm)
      rw [he]
      exact (G.fixed_iff _ _).mp (map_zero _)
    rw [← Int.toNat_of_nonneg hq]
    exact hdeg _ _

def forget (e : C ≃ₐ[K] J.Gr) (h : J.space (-1) = ⊥) :
    Associated K J (concentrated C) (concentrated R) where
  equiv := e
  bottom := h
  induced q z := by
    by_cases hq : q = 0
    · refine ⟨fun _ m => ?_,fun _ => Or.inl hq⟩
      obtain ⟨x,hx⟩ := component_mem J m (e z)
      exact ⟨x,Or.inl hq,hx⟩
    constructor
    · intro hz m
      rw [hz.resolve_left hq,map_zero,map_zero]
      exact ⟨0,Or.inr rfl,map_zero _⟩
    intro hz
    refine Or.inr (e.injective ?_)
    apply J.component_ext
    intro m
    obtain ⟨x,hx,he⟩ := hz m
    have hn : x = 0 := Subtype.ext (hx.resolve_left hq)
    rw [← he,hn,map_zero,map_zero,map_zero]

theorem domain [IsDomain C] (e : C ≃ₐ[K] J.Gr) (h : J.space (-1) = ⊥) : IsDomain R :=
  ((forget e h).split (concentratedGrading K C) (concentratedGrading K R)).domain

end Associated
end CharTwo.Vertex.Transfer
