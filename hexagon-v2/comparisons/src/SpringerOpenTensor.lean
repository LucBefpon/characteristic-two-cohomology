import SpringerGlobalSections

/-!
# Multiplying sections on any nonempty open

Over O(U), the sections of a fractional line still have an inverse.
The product with its inverse already contains 1 by global generation
of the unit ideal. This gives a tensor equivalence even for nonaffine
opens. The scalar action is evaluation in the common function field.
-/
noncomputable section
namespace SpringerAffine.OpenTensor
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 160000

variable {R : Type} [CommRing R] [IsDomain R] {U : Open R} {I J : Submodule R (F R)}

def evaluate (q : U) : Functions U →+* F R where
  toFun a := a.val q
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

section
variable [Algebra (Functions U) (F R)] {q : U}
    (hq : ∀ z : Functions U, algebraMap (Functions U) (F R) z = z.val q)
include hq

theorem field : IsFractionRing (Functions U) (F R) := by
  have hi : Function.Injective (algebraMap (Functions U) (F R)) :=
    fun a b e => functions_ext q ((hq a).symm.trans (e.trans (hq b)))
  let := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective R z
  refine ⟨algebraMap R (Functions U) a,algebraMap R (Functions U) b,?_⟩
  rw [hq,hq]
  exact h.symm

def piece (I : Submodule R (F R)) : Submodule (Functions U) (F R) where
  carrier := On I U
  zero_mem' := (On I U).zero_mem
  add_mem' := (On I U).add_mem
  smul_mem' a _ hx := by
    rw [Algebra.smul_def,hq]
    exact reg_mul (functions_reg a q) hx

theorem one : piece hq 1 = 1 := by
  ext z
  rw [Submodule.mem_one]
  exact ⟨fun hz => ⟨⟨fun _ => z,z,hz,rfl⟩,hq _⟩,by
    rintro ⟨a,rfl⟩
    rw [hq]
    exact functions_reg a q⟩

theorem product_le : piece hq I * piece hq J ≤ piece hq (I * J) :=
  Submodule.mul_le.mpr fun _ hx _ hy => on_mul hx hy

theorem invert (he : I * J = 1) : piece hq I * piece hq J = 1 := by
  refine le_antisymm ((product_le hq).trans_eq (by rw [he,one hq])) ?_
  apply Submodule.one_le.mpr
  have h : (1 : F R) ∈ I*J := by rw [he]; exact Submodule.one_le.mp le_rfl
  refine Submodule.mul_induction_on h ?_ ?_
  · exact fun _ hx _ hy => Submodule.mul_mem_mul (constant U hx) (constant U hy)
  exact fun _ _ hx hy => Submodule.add_mem _ hx hy

theorem product (I J : FractionUnits R) :
    piece hq I.val * piece hq J.val = piece hq (I*J).val := by
  apply le_antisymm (product_le hq)
  have h : piece hq (I*J).val * piece hq J.inv ≤ piece hq I.val := by
    apply (product_le hq).trans
    change piece hq ((I*J)*J⁻¹).val ≤ _
    rw [mul_inv_cancel_right]
  calc
    piece hq (I*J).val = piece hq (I*J).val * (piece hq J.inv * piece hq J.val) := by
      rw [invert (I := J.inv) (J := J.val) hq J.inv_mul,mul_one]
    _ = piece hq (I*J).val * piece hq J.inv * piece hq J.val := (mul_assoc _ _ _).symm
    _ ≤ piece hq I.val * piece hq J.val := by gcongr

def tensor (I J : FractionUnits R) :
    piece hq I.val ⊗[Functions U] piece hq J.val ≃ₗ[Functions U] piece hq (I*J).val := by
  let := field hq
  exact (Lines.product (piece hq I.val) (invert hq J.mul_inv)).trans
    (LinearEquiv.ofEq _ _ (product hq I J))

theorem tensor_apply (I J : FractionUnits R) (a : piece hq I.val) (b : piece hq J.val) :
    (tensor hq I J (a ⊗ₜ[Functions U] b)).val = a.val*b.val := rfl

end

#print axioms field
#print axioms invert
#print axioms product
#print axioms tensor
#print axioms tensor_apply
end SpringerAffine.OpenTensor
