import PhaseTwo.SquarePairRegular

/-! # Rationality at the generic point versus rationality over every field -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)


def AllForward : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] (x : G.Cone →ₐ[K] R),
    ∃! y, Paired red x y

def FieldsForward : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (x : G.Cone →ₐ[K] R), ∃ y, Paired red x y

theorem all_forward (ha : DerivedCover.Absolute red) : AllForward red := by
  obtain ⟨e,he,_⟩ := pair_iso red ha
  intro R _ _ _ x
  have h : Paired red x (x.comp e.toAlgHom) := he.map x
  exact ⟨_,h,fun _ hy => hy.right h⟩

theorem forward_generic_iff [IsDomain G.Cone] :
    (∃! f, Paired red (generic K G.Cone) f) ↔ DerivedCover.Absolute red :=
  ⟨fun h => absolute_of_forward_generic red h.exists.choose_spec,
    fun h => all_forward red h _ (generic K G.Cone)⟩

theorem forward_field_squares [IsDomain G.Cone] :
    (∀ b, ∃ c : FractionRing G.Cone, c^2 = algebraMap G.Cone _ (forward red b)) ↔
      DerivedCover.Absolute red :=
  (group_exists red (generic K G.Cone)).symm.trans (forward_generic_iff red)

theorem fields_forward_iff : FieldsForward red ↔ DerivedCover.Absolute red := by
  let := (domains red).1
  exact ⟨fun h => absolute_of_forward_generic red (h _ (generic K G.Cone)).choose_spec,
    fun h R _ _ x => (all_forward red h R x).exists⟩

theorem all_forward_iff : AllForward red ↔ DerivedCover.Absolute red :=
  ⟨fun h => (fields_forward_iff red).mp (fun R _ _ x => (h R x).exists),all_forward red⟩

theorem forward_ring_squares : (∀ b, ∃ c, c^2 = forward red b) ↔ DerivedCover.Absolute red := by
  let := (domains red).1
  constructor
  · intro h
    apply (forward_field_squares red).mp
    intro b
    obtain ⟨c,hc⟩ := h b
    exact ⟨algebraMap G.Cone _ c,by rw [← map_pow,hc]⟩
  exact fun h => (group_exists red (AlgHom.id K G.Cone)).mp
    (all_forward red h _ (AlgHom.id K G.Cone))

def AllBackward : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] (x : G.Involutions →ₐ[K] R),
    ∃! y, Paired red y x

def FieldsBackward : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (x : G.Involutions →ₐ[K] R), ∃ y, Paired red y x

theorem all_backward (ha : DerivedCover.Absolute red) : AllBackward red := by
  obtain ⟨e,he,_⟩ := pair_iso red ha
  intro R _ _ _ x
  have h : Paired red (x.comp e.symm.toAlgHom) x := ((identity_symm red).mp he).map x
  exact ⟨_,h,fun _ hy => hy.left h⟩

theorem backward_generic_iff [IsDomain G.Involutions] :
    (∃! f, Paired red f (generic K G.Involutions)) ↔ DerivedCover.Absolute red :=
  ⟨fun h => absolute_of_backward_generic red h.exists.choose_spec,
    fun h => all_backward red h _ (generic K G.Involutions)⟩

theorem backward_field_squares [IsDomain G.Involutions] :
    (∀ b, ∃ c : FractionRing G.Involutions, c^2 = algebraMap G.Involutions _ (backward red b)) ↔
      DerivedCover.Absolute red :=
  (cone_exists red (generic K G.Involutions)).symm.trans (backward_generic_iff red)

theorem fields_backward_iff : FieldsBackward red ↔ DerivedCover.Absolute red := by
  let := (domains red).2
  exact ⟨fun h => absolute_of_backward_generic red (h _ (generic K G.Involutions)).choose_spec,
    fun h R _ _ x => (all_backward red h R x).exists⟩

theorem all_backward_iff : AllBackward red ↔ DerivedCover.Absolute red :=
  ⟨fun h => (fields_backward_iff red).mp (fun R _ _ x => (h R x).exists),all_backward red⟩

theorem backward_ring_squares : (∀ b, ∃ c, c^2 = backward red b) ↔ DerivedCover.Absolute red := by
  let := (domains red).2
  constructor
  · intro h
    apply (backward_field_squares red).mp
    intro b
    obtain ⟨c,hc⟩ := h b
    exact ⟨algebraMap G.Involutions _ c,by rw [← map_pow,hc]⟩
  exact fun h => (cone_exists red (AlgHom.id K G.Involutions)).mp
    (all_backward red h _ (AlgHom.id K G.Involutions))

end
end PhaseTwo.SquarePair
