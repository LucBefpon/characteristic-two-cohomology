import CharTwo.SymbolSectionExtension

/-!
# Passing tests from global functions to punctured sections

Density tested by a family of point evaluations, and agreement of two
point evaluations, both pass through a principal cover by clearing a
denominator. These tests are independent of smoothness.
-/
namespace CharTwo.Symbol.SectionPull
open Vertex.Cover
noncomputable section
set_option autoImplicit false

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
  [Fintype ι] [DecidableEq ι] (r : ι → R) (f : R →ₐ[K] A)
  (cover : Ideal.span (Set.range (f ∘ r)) = ⊤)

theorem clear_value (y : sections r) (i : ι) : ∃ (n : ℕ) (x : R),
    pull r f cover y * f (r i)^n = f x := by
  obtain ⟨n,x,hx⟩ := clear r y i
  exact ⟨n,x,by rw [← map_pow]; exact value_mul r f cover y hx⟩

theorem zero_of_test (S : A → Prop) (hS : ∀ a, S a → ∀ b, S (a*b))
    (h : ∀ x, S (f x) → f x = 0) (y : sections r) (hy : S (pull r f cover y)) :
    pull r f cover y = 0 := by
  apply cancel r f cover
  intro i
  obtain ⟨n,x,hx⟩ := clear_value r f cover y i
  exact ⟨n,hx.trans ((h x (hx ▸ hS _ hy _)).trans (zero_mul _).symm)⟩

theorem point_eq (p q : A →ₐ[K] K) (h : ∀ x, p (f x) = q (f x))
    (y : sections r) : p (pull r f cover y) = q (pull r f cover y) := by
  have hp := congrArg (Ideal.map p) cover
  rw [Ideal.map_span, ← Set.range_comp, Ideal.map_top] at hp
  apply cancel r (p.comp f) hp
  intro i
  obtain ⟨n,x,hx⟩ := clear_value r f cover y i
  refine ⟨n,?_⟩
  rw [AlgHom.comp_apply,← map_pow,← map_mul,hx,h,map_pow,h,← map_pow,← map_mul,hx]

end
end CharTwo.Symbol.SectionPull
