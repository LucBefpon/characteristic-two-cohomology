import CharTwo.BarJacobsonDual
import CharTwo.BarJacobsonSplit

/-!
# Field degree for restricted families of derivations in characteristic two

No finiteness of the indexing type is assumed.  The degree is computed from
the rank of the span over the large field, which may be supplied separately
from the descriptions of the constants and the restricted operations.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {ι : Type*} {F : Type*} [Field F]

/-- The common constant field of a family of additive derivations. -/
def constants (D : ι → F →+ F) (hD : ∀ i, Leibniz (D i)) : Subfield F where
  carrier := {z | ∀ i, D i z = 0}
  mul_mem' := by
    intro a b ha hb i
    rw [hD i, ha i, hb i, mul_zero, mul_zero, add_zero]
  one_mem' i := (hD i).one
  add_mem' := by
    intro a b ha hb i
    rw [map_add, ha i, hb i, add_zero]
  zero_mem' i := map_zero _
  neg_mem' := by
    intro a ha i
    rw [map_neg, ha i, neg_zero]
  inv_mem' := by
    intro a ha i
    by_cases h : a = 0
    · rw [h, inv_zero, map_zero]
    · have t := hD i a a⁻¹
      rw [mul_inv_cancel₀ h, (hD i).one, ha i, mul_zero, add_zero] at t
      exact (mul_eq_zero.mp t.symm).resolve_left h

theorem mem_constants {D : ι → F →+ F} {hD : ∀ i, Leibniz (D i)} {z : F} :
    z ∈ constants D hD ↔ ∀ i, D i z = 0 := Iff.rfl

variable [CharP F 2]

/-- Choosing dual evaluations normalizes the span. Its squares and
commutators then vanish, since all their coordinate evaluations vanish. -/
theorem normalize (E : Type*) [Field E] [Algebra E F]
    (D : ι → F →+ F)
    (hE : ∀ a, a ∈ Set.range (algebraMap E F) ↔ ∀ i, D i a = 0)
    (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators D)] :
    ∃ (x : Fin (Module.finrank F (operators D)) → F)
      (d : Fin (Module.finrank F (operators D)) → F →+ F),
      operators d = operators D ∧ Partials E d x := by
  obtain ⟨x, d, hspan, hdx, hsep⟩ := dual_operators (operators D)
  have hd (i) : d i ∈ operators D := by
    simpa only [hspan] using generator_mem d i
  have hl (i) : Leibniz (d i) := leibniz_of_mem hD (hd i)
  have hzero (i j k) : d i (d j (x k)) = 0 := by
    rw [hdx]
    split
    · exact (hl i).one
    · exact map_zero _
  refine ⟨x, d, hspan, hl, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hE]
    constructor
    · exact fun hz i => zero_of_mem hz (hd i)
    · intro hz i
      apply zero_of_mem hz
      rw [hspan]
      exact generator_mem D i
  · intro i
    rw [hdx, ite_eq_left rfl]
  · intro i j hij
    rw [hdx, ite_eq_right (Ne.symm hij)]
  · intro i z
    have h := hsep _ (square_mem hD hsq hcomm (hd i)) (hzero i i)
    exact DFunLike.congr_fun h z
  · intro i j z
    have h := hsep _ (bracket_mem hD hcomm (hd i) (hd j)) (by
      intro k
      rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        hzero, hzero, add_zero])
    exact CharTwo.add_eq_zero.mp (DFunLike.congr_fun h z)

/-- Field-degree formula, for a given embedding of the field of constants. -/
theorem degree_range (E : Type*) [Field E] [Algebra E F] (D : ι → F →+ F)
    (hE : ∀ a, a ∈ Set.range (algebraMap E F) ↔ ∀ i, D i a = 0)
    (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators D)] :
    Module.Finite E F ∧ Module.finrank E F = 2 ^ Module.finrank F (operators D) := by
  obtain ⟨_, _, _, h⟩ := normalize E D hE hD hsq hcomm
  simpa only [Fintype.card_fin] using h.degree

/-- Jacobson's field-degree formula in characteristic two. -/
theorem degree (E : Subfield F) (D : ι → F →+ F)
    (hE : ∀ a, a ∈ E ↔ ∀ i, D i a = 0)
    (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators D)] :
    Module.Finite E F ∧ Module.finrank E F = 2 ^ Module.finrank F (operators D) := by
  apply degree_range E D _ hD hsq hcomm
  intro a
  rw [← hE]
  exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

end

end CharTwo.Jacobson
