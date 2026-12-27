import PhaseTwo.OrbitFieldLabelsTower
import PhaseTwo.OrbitFieldLabelsDescent
import PhaseTwo.OrbitFieldLabelsAction

/-! Relative descent over intermediate fields, including the order on the descended ideals. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open OrbitField OrbitFieldSplit HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)

variable (F : IntermediateField K L)
    {D U : Type} [CommRing D] [Algebra F D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K F i) (w : Scalar.Extends F L k)

theorem forall_restrict (p : (L ≃ₐ[K] L) → Prop) :
    (∀ ρ : L ≃ₐ[F] L, p (ρ.restrictScalars K)) ↔ ∀ σ ∈ F.fixingSubgroup, p σ :=
  ⟨fun e σ hσ => e (F.fixingSubgroupEquiv ⟨σ,hσ⟩), fun e ρ =>
    e _ (F.fixingSubgroupEquiv.symm ρ).property⟩

theorem relative_descent [FiniteDimensional K L] [IsGalois K L] (I : Ideal C) :
    (∃ J : Ideal D, J.map (transition h v w) = I) ↔
      ∀ σ ∈ F.fixingSubgroup, translate h σ I = I := by
  let := IsGalois.tower_top_of_isGalois K F L
  rw [defined_iff (transition_extends h v w)]
  simp only [translate_restrict]
  exact forall_restrict F (fun σ => translate h σ I = I)

variable {X Y : Type} [LE X] [LE Y] (f : X ↪o Y) (P : Set Y)
    (hP : ∀ y, (∃ x, f x = y) ↔ y ∈ P)

def isoOfRange : X ≃o P := by
  let g : X ↪o P :=
    { toFun := fun x => ⟨f x,(hP _).mp ⟨x,rfl⟩⟩
      inj' := fun _ _ h => f.injective (congrArg Subtype.val h)
      map_rel_iff' := fun {_ _} => f.map_rel_iff }
  apply OrderIso.ofSurjective g
  intro y
  obtain ⟨x,hx⟩ := (hP _).mpr y.property
  exact ⟨x,Subtype.ext hx⟩

theorem isoOfRange_apply (x : X) : (isoOfRange f P hP x).val = f x := rfl

end
end PhaseTwo.OrbitFieldLabels
