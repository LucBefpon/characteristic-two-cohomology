import PhaseTwo.ClausesCentral
import PhaseTwo.RepDCompose

/-!
# Descent of finiteness, flatness and purity

The unit map on tensor products reflects finite generation. The same
module tests descend flatness past a pure extension of the target.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [CommRing S] [CommRing T]

open TensorProduct.AlgebraTensorModule

section
variable [Algebra R S] {M : Type} [AddCommGroup M] [Module R M]

theorem tensor_support (x : S ⊗[R] M) :
    ∃ F : Finset M, ∀ P : Submodule R M, (∀ m ∈ F, m ∈ P) →
      P.mkQ.baseChange S x = 0 := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    refine ⟨{m},fun P h => ?_⟩
    have hm : P.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (h m (Finset.mem_singleton_self _))
    rw [LinearMap.baseChange_tmul,hm,TensorProduct.tmul_zero]
  | add a b ha hb =>
    obtain ⟨F,hF⟩ := ha
    obtain ⟨G,hG⟩ := hb
    refine ⟨F ∪ G,fun P h => ?_⟩
    rw [map_add,hF P (fun m hm => h m (Finset.mem_union_left _ hm)),
      hG P (fun m hm => h m (Finset.mem_union_right _ hm)),zero_add]

theorem finite_descend (h : OrbitOpen.Pure R S)
    (hf : Module.Finite S (S ⊗[R] M)) : Module.Finite R M := by
  classical
  choose F hF using fun x : S ⊗[R] M => tensor_support x
  obtain ⟨U,hU⟩ := hf.fg_top
  let X := U.biUnion F
  let P := Submodule.span R (X : Set M)
  have hker : Submodule.span S (U : Set (S ⊗[R] M)) ≤ LinearMap.ker (P.mkQ.baseChange S) := by
    apply Submodule.span_le.mpr
    intro x hx
    exact hF x P fun m hm => Submodule.subset_span (Finset.mem_biUnion.mpr ⟨x,hx,hm⟩)
  rw [hU] at hker
  refine ⟨X,top_unique ?_⟩
  intro m _
  have hz : P.mkQ.baseChange S ((1 : S) ⊗ₜ[R] m) = 0 := hker trivial
  rw [LinearMap.baseChange_tmul] at hz
  exact (Submodule.Quotient.mk_eq_zero P).mp
    (h (M ⧸ P) (hz.trans (TensorProduct.tmul_zero _ _).symm))

variable [Algebra S T] [Algebra R T] [IsScalarTower R S T]

theorem faithful_trans (h : Faithful R S) (k : Faithful S T) : Faithful R T := by
  refine ⟨OrbitOpen.Flat.trans (S := S) h.flat k.flat,?_⟩
  intro M _ _ x y he
  exact h.pure M (OrbitOpen.Pure.preimage (S := S) k.pure he)

theorem faithful_descend (h : Faithful R T) (k : OrbitOpen.Pure S T) : Faithful R S := by
  refine ⟨?_,?_⟩
  · intro M N _ _ _ _ f hf x y he
    have heq (z : S ⊗[R] M) :
        f.lTensor T ((cancelBaseChange R S S T M) ((1 : T) ⊗ₜ[S] z)) =
        (cancelBaseChange R S S T N) ((1 : T) ⊗ₜ[S] f.lTensor S z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => rw [cancelBaseChange_tmul,LinearMap.lTensor_tmul,
          LinearMap.lTensor_tmul,cancelBaseChange_tmul]
      | add _ _ hx hy =>
        rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,TensorProduct.tmul_add,map_add]
    apply k (S ⊗[R] M)
    apply (cancelBaseChange R S S T M).injective
    apply h.flat f hf
    rw [TensorProduct.mk_apply,TensorProduct.mk_apply,heq,heq,he]
  intro M _ _ x y he
  apply h.pure M
  apply (cancelBaseChange R S S T M).symm.injective
  rw [TensorProduct.mk_apply,TensorProduct.mk_apply,cancelBaseChange_symm_tmul,
    cancelBaseChange_symm_tmul]
  exact congrArg (TensorProduct.mk S T _ 1) he

end

end PhaseTwo.Rep
