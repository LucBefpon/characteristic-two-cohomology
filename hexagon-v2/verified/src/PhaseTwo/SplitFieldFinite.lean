import PhaseTwo.SplitFieldRational

/-! # Simultaneous descent of finitely many Laurent expansions to a finite Galois field -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}

theorem finite_coefficients {P : (G.extendField L).Flag} {S : Finset A}
    {E : IntermediateField K L} (h : ∀ a ∈ S, DefinedOn P a E) :
    ∃ t : Finset L, (∀ z ∈ t, z ∈ E) ∧
      ∀ D : IntermediateField K L, (∀ z ∈ t, z ∈ D) → ∀ a ∈ S, DefinedOn P a D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨s,c,hc,he⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨t,ht,hh⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨s.image c ∪ t,fun z hz => ?_,fun D hd b hb => ?_⟩
    · rcases Finset.mem_union.mp hz with hz|hz
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact hc i hi
      exact ht z hz
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨s,c,fun i hi => hd _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),he⟩
    exact hh D (fun z hz => hd z (Finset.mem_union_right _ hz)) _ hb

theorem finite_galois [Normal K L] {t : Finset L} (h : ∀ z ∈ t, z ∈ separableClosure K L) :
    ∃ D : IntermediateField K L, FiniteDimensional K D ∧ IsGalois K D ∧ ∀ z ∈ t, z ∈ D := by
  let M := IntermediateField.adjoin K (t : Set L)
  let : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)
  let : Algebra.IsSeparable K M := (le_separableClosure_iff K L M).mp
    (IntermediateField.adjoin_le_iff.mpr fun z hz => h z hz)
  let D := IntermediateField.normalClosure K M L
  exact ⟨D,inferInstance,IsGalois.mk,fun z hz =>
    M.le_normalClosure (IntermediateField.subset_adjoin K _ hz)⟩

variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [IsAlgClosed L]

theorem finite_chart [Algebra.IsAlgebraic K L] (red : G.Reductive) (S : Finset A) :
    ∃ D : IntermediateField K L, FiniteDimensional K D ∧ IsGalois K D ∧
      ∃ P : (G.extendField L).Flag, ∀ a ∈ S, DefinedOn P a D := by
  obtain ⟨P,hP⟩ := separable (L := L) red S
  obtain ⟨t,ht,hd⟩ := finite_coefficients hP
  let : IsAlgClosure K L := ⟨inferInstance,inferInstance⟩
  obtain ⟨D,hf,hg,hD⟩ := finite_galois ht
  exact ⟨D,hf,hg,P,hd D hD⟩

end
end PhaseTwo.SplitField
