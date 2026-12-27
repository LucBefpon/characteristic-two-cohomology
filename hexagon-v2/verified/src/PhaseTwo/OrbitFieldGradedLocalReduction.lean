import PhaseTwo.OrbitFieldGradedLocalNilStable
import CharTwo.ScalarQuotient

/-! # Comparing reduction and arbitrary scalar extension -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    {j : A →+* B} (w : Scalar.Extends K L j)

def reduceInput (K L A : Type) [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] : L ⊗[K] A →ₐ[L] L ⊗[K] Reduced A :=
  Algebra.TensorProduct.map (AlgHom.id L L) (Ideal.Quotient.mkₐ K (nilradical A))

theorem reduceInput_surj : Function.Surjective (reduceInput K L A) :=
  Algebra.TensorProduct.map_surjective _ _ (fun c => ⟨c,rfl⟩) (Ideal.Quotient.mkₐ_surjective _ _)

theorem reduced_isReduced (R : Type) [CommRing R] : IsReduced (Reduced R) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

def reduceMap : L ⊗[K] Reduced A →ₐ[L] Reduced B :=
  (Ideal.Quotient.liftₐ ((nilradical A).map j) (Ideal.Quotient.mkₐ L (nilradical B))
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (nil_map_le j hx)).comp
    (w.quotient_map (nilradical A)).equiv.toAlgHom

theorem reduceMap_tmul (c : L) (a : A) :
    reduceMap w (c ⊗ₜ[K] Ideal.Quotient.mk (nilradical A) a) =
      c • Ideal.Quotient.mk (nilradical B) (j a) := by
  unfold reduceMap
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    Scalar.Extends.equiv_tmul,map_smul]
  rfl

theorem reduceMap_input (x : L ⊗[K] A) :
    reduceMap w (reduceInput K L A x) = Ideal.Quotient.mk _ (w.equiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c a =>
    change reduceMap w (c ⊗ₜ[K] Ideal.Quotient.mk (nilradical A) a) =
      (Ideal.Quotient.mkₐ L (nilradical B)) (w.equiv (c ⊗ₜ[K] a))
    rw [reduceMap_tmul,w.equiv_tmul,map_smul]
    rfl

theorem reduceMap_surj : Function.Surjective (reduceMap w) := by
  intro b
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨reduceInput K L A (w.equiv.symm z),by rw [reduceMap_input,w.equiv.apply_symm_apply]⟩

theorem reduceMap_ker : nilradical (L ⊗[K] Reduced A) = RingHom.ker (reduceMap w) := by
  have := reduced_isReduced B
  ext x
  rw [mem_nilradical,RingHom.mem_ker]
  refine ⟨fun hx => IsNilpotent.eq_zero (hx.map _),fun hx => ?_⟩
  obtain ⟨y,rfl⟩ := reduceInput_surj x
  rw [reduceMap_input,Ideal.Quotient.eq_zero_iff_mem,mem_nilradical] at hx
  have hy := hx.map w.equiv.symm
  rw [AlgEquiv.symm_apply_apply] at hy
  exact hy.map _

def reduceEquiv : Reduced (L ⊗[K] Reduced A) ≃ₐ[L] Reduced B :=
  (Ideal.quotientEquivAlgOfEq L (reduceMap_ker w)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (reduceMap_surj w))

theorem reduceEquiv_mk (x : L ⊗[K] Reduced A) :
    reduceEquiv w (Ideal.Quotient.mk _ x) = reduceMap w x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (reduceMap_surj w) x


theorem original_input (x : L ⊗[K] A) :
    reduceMap (Scalar.Extends.original K L A) (reduceInput K L A x) = Ideal.Quotient.mk _ x := by
  rw [reduceMap_input]
  apply congrArg
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul c a =>
    rw [Scalar.Extends.equiv_tmul,← Scalar.smul_one (c := c)]
    rfl

theorem reduction_bijective :
    Function.Bijective (reduceMap w) ↔ IsReduced (L ⊗[K] Reduced A) := by
  have := reduced_isReduced B
  refine ⟨fun h => isReduced_of_injective _ h.1,fun h => ⟨?_,reduceMap_surj _⟩⟩
  intro x y he
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical,reduceMap_ker w,RingHom.mem_ker,map_sub,he,sub_self]

include w in
theorem reduction_iff :
    (nilradical A).map j = nilradical B ↔ IsReduced (L ⊗[K] Reduced A) := by
  constructor
  · intro h
    let e := (w.quotient_map (nilradical A)).equiv.trans (Ideal.quotientEquivAlgOfEq L h)
    have := reduced_isReduced B
    exact isReduced_of_injective e e.injective
  intro h
  let : IsReduced (L ⊗[K] (A ⧸ (⊥ : Ideal A).radical)) := h
  have ht := w.map_radical (⊥ : Ideal A)
  rw [Ideal.map_bot] at ht
  exact ht

def reducedChange (h : (nilradical A).map j = nilradical B) :
    L ⊗[K] Reduced A ≃ₐ[L] Reduced B :=
  AlgEquiv.ofBijective (reduceMap w) ((reduction_bijective w).mpr ((reduction_iff w).mp h))

end
end PhaseTwo.OrbitFieldGradedLocal
