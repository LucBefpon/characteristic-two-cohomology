import PhaseTwo.OrbitFieldLabelsSemilinear

/-! Order actions and the fields determined by individual stabilizers. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra E S]
    {j : R →+* S} (h : Scalar.Extends K E j)
    (σ τ : E ≃ₐ[K] E)

/-- An order action of a Galois group, without installing a global action instance. -/
structure LabelAction (K E X : Type) [Field K] [Field E] [Algebra K E] [LE X] where
  move : (E ≃ₐ[K] E) → (X ≃o X)
  move_one : ∀ i, move 1 i = i
  move_mul : ∀ σ τ i, move (σ*τ) i = move σ (move τ i)

def labelAction (P : Set (Ideal S))
    (hP : ∀ σ I, I ∈ P → translate h σ I ∈ P) : LabelAction K E P where
  move σ :=
    { toFun := fun i => ⟨translate h σ i.val, hP _ _ i.property⟩
      invFun := fun i => ⟨translate h σ⁻¹ i.val, hP _ _ i.property⟩
      left_inv := fun i => Subtype.ext (by
        change translate h σ⁻¹ (translate h σ i.val) = i.val
        rw [← translate_mul,inv_mul_cancel,translate_one])
      right_inv := fun i => Subtype.ext (by
        change translate h σ (translate h σ⁻¹ i.val) = i.val
        rw [← translate_mul,mul_inv_cancel,translate_one])
      map_rel_iff' := fun {_ _} => translate_le h σ }
  move_one i := Subtype.ext (translate_one h i.val)
  move_mul σ τ i := Subtype.ext (translate_mul h σ τ i.val)

namespace LabelAction
variable {X : Type} [LE X] (s : LabelAction K E X)

abbrev action : MulAction (E ≃ₐ[K] E) X where
  smul σ i := s.move σ i
  one_smul := s.move_one
  mul_smul := s.move_mul

def fixed : Set X := {i | ∀ σ, s.move σ i = i}

def orbit (i : X) : Set X := Set.range fun σ => s.move σ i

def stabilizer (i : X) : Subgroup (E ≃ₐ[K] E) :=
  let := s.action
  MulAction.stabilizer (E ≃ₐ[K] E) i

theorem mem_stabilizer (i : X) : σ ∈ s.stabilizer i ↔ s.move σ i = i := Iff.rfl

def field (i : X) : IntermediateField K E := IntermediateField.fixedField (s.stabilizer i)

theorem mem_field (i : X) (x : E) : x ∈ s.field i ↔ ∀ σ, s.move σ i = i → σ x = x :=
  IntermediateField.mem_fixedField_iff _ _

theorem orbit_card (i : X) : Nat.card (s.orbit i) * Nat.card (s.stabilizer i) =
    Nat.card (E ≃ₐ[K] E) := by
  let := s.action
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (E ≃ₐ[K] E) i)

variable [FiniteDimensional K E] [IsGalois K E]

omit [IsGalois K E] in
theorem fixing_field (i : X) : (s.field i).fixingSubgroup = s.stabilizer i :=
  IntermediateField.fixingSubgroup_fixedField _

theorem field_le_iff (i : X) (F : IntermediateField K E) :
    s.field i ≤ F ↔ ∀ σ ∈ F.fixingSubgroup, s.move σ i = i :=
  IsGalois.fixedField_le_iff_fixingSubgroup_le.trans
    ⟨fun h _ hσ => h hσ,fun e _ hσ => e _ hσ⟩

theorem field_degree (i : X) : Module.finrank K (s.field i) = Nat.card (s.orbit i) := by
  have h := s.orbit_card i
  rw [← IntermediateField.finrank_fixedField_eq_card,IsGalois.card_aut_eq_finrank] at h
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := s.field i) (M := E))
  rw [Module.finrank_mul_finrank]
  exact h.symm

end LabelAction

end
end PhaseTwo.OrbitFieldLabels
