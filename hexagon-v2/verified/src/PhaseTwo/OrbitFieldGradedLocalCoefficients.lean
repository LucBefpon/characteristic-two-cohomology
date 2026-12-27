import PhaseTwo.OrbitFieldGradedLocalExtend

/-! # Finite coefficient fields for tensors and finite families -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

def Defined (D : IntermediateField K L) (x : L ⊗[K] A) : Prop :=
  ∃ y : D ⊗[K] A, x = up K D L A y

variable {D : IntermediateField K L}

theorem defined_top (x : L ⊗[K] A) : Defined (⊤ : IntermediateField K L) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,(map_add _ _ _).symm⟩
  | tmul c x =>
    exact ⟨(⟨c,trivial⟩ : (⊤ : IntermediateField K L)) ⊗ₜ[K] x,by rw [up_tmul]; rfl⟩

theorem Defined.coefficients {x : L ⊗[K] A} (hx : Defined D x) :
    ∃ S : Finset L, (∀ c ∈ S, c ∈ D) ∧
      ∀ F : IntermediateField K L, (∀ c ∈ S, c ∈ F) → Defined F x := by
  classical
  obtain ⟨y,rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    obtain ⟨S,hS,hs⟩ := hy
    obtain ⟨T,hT,ht⟩ := hz
    refine ⟨S ∪ T,fun c hc => (Finset.mem_union.mp hc).elim (hS c) (hT c),fun F hf => ?_⟩
    obtain ⟨u,hu⟩ := hs F fun c hc => hf c (Finset.mem_union_left _ hc)
    obtain ⟨v,hv⟩ := ht F fun c hc => hf c (Finset.mem_union_right _ hc)
    exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
  | tmul c x =>
    refine ⟨{c.val},fun b hb => (Finset.mem_singleton.mp hb).symm ▸ c.property,
      fun F hf => ⟨(⟨c.val,hf _ (Finset.mem_singleton_self _)⟩ : F) ⊗ₜ[K] x,?_⟩⟩
    rw [up_tmul,up_tmul]
    rfl

theorem family {ι : Type} {S : Finset ι} (v : ι → L ⊗[K] A)
    (hv : ∀ i ∈ S, Defined D (v i)) :
    ∃ T : Finset L, (∀ c ∈ T, c ∈ D) ∧
      ∀ F : IntermediateField K L, (∀ c ∈ T, c ∈ F) → ∀ i ∈ S, Defined F (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨T,hT,ht⟩ := (hv i (Finset.mem_insert_self _ _)).coefficients
    obtain ⟨U,hU,hu⟩ := ih fun j hj => hv j (Finset.mem_insert_of_mem hj)
    refine ⟨T ∪ U,fun c hc => (Finset.mem_union.mp hc).elim (hT c) (hU c),fun F hf j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ht F fun c hc => hf c (Finset.mem_union_left _ hc)
    exact hu F (fun c hc => hf c (Finset.mem_union_right _ hc)) _ hj

end
end PhaseTwo.OrbitFieldGradedLocal
