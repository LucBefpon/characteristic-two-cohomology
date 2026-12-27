import CharTwo.VertexDualityDeterminant

/-!
# Universal differentials of the ambient polynomial ring

The module of differentials is the free scalar extension of the variable
space.  The polynomial differential and its universal property are proved
directly, without an appeal to smoothness or a density criterion.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι]

abbrev Forms (K σ ι : Type) [Field K] :=
  PolyRing K σ ι ⊗[K] ↥(linearForms K σ ι)

def dBasis (K σ ι : Type) [Field K] :
    Module.Basis (ι ⊕ σ) (PolyRing K σ ι) (Forms K σ ι) :=
  (variableBasis K σ ι).baseChange (PolyRing K σ ι)

def coordD (i : ι ⊕ σ) : Module.End K (PolyRing K σ ι) :=
  (flatten K σ ι).toLinearEquiv.toLinearMap.comp
    ((pderiv i).toLinearMap.comp (flatten K σ ι).symm.toLinearEquiv.toLinearMap)

omit [Fintype σ] [Fintype ι] in
theorem coordD_apply (i : ι ⊕ σ) (p : PolyRing K σ ι) :
    coordD i p = flatten K σ ι (pderiv i ((flatten K σ ι).symm p)) := rfl

omit [Fintype σ] [Fintype ι] in
theorem coordD_mul (i : ι ⊕ σ) (p q : PolyRing K σ ι) :
    coordD i (p*q) = p * coordD i q + q * coordD i p := by
  rw [coordD_apply,coordD_apply,coordD_apply,map_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

def exteriorD (K σ ι : Type) [Field K] [Fintype σ] [Fintype ι] :
    Derivation K (PolyRing K σ ι) (Forms K σ ι) where
  toFun p := ∑ i, coordD i p • dBasis K σ ι i
  map_add' p q := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c p := by simp only [map_smul,RingHom.id_apply,smul_assoc,Finset.smul_sum]
  map_one_eq_zero' := by
    change (∑ i, coordD i (1 : PolyRing K σ ι) • dBasis K σ ι i) = 0
    simp only [coordD_apply,map_one,Derivation.map_one_eq_zero,map_zero,zero_smul,Finset.sum_const_zero]
  leibniz' p q := by
    change (∑ i, coordD i (p*q) • dBasis K σ ι i) = p • (∑ i, coordD i q • dBasis K σ ι i) +
      q • (∑ i, coordD i p • dBasis K σ ι i)
    simp only [coordD_mul,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem exteriorD_apply (p : PolyRing K σ ι) :
    exteriorD K σ ι p = ∑ i, coordD i p • dBasis K σ ι i := rfl

theorem exteriorD_vars (i : ι ⊕ σ) :
    exteriorD K σ ι (vars K σ ι i) = dBasis K σ ι i := by
  classical
  rw [exteriorD_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [coordD_apply,vars,AlgEquiv.symm_apply_apply,pderiv_X_self,map_one,one_smul]
  intro j _ hj
  rw [coordD_apply,vars,AlgEquiv.symm_apply_apply,pderiv_X_of_ne hj.symm,map_zero,zero_smul]

theorem exteriorD_linear (x : linearForms K σ ι) :
    exteriorD K σ ι x.val = 1 ⊗ₜ[K] x := by
  have he : (exteriorD K σ ι).toLinearMap.comp (linearForms K σ ι).subtype =
      TensorProduct.mk K (PolyRing K σ ι) (linearForms K σ ι) 1 := by
    apply (variableBasis K σ ι).ext
    intro i
    change exteriorD K σ ι (variableBasis K σ ι i).val = _
    rw [variableBasis_apply,exteriorD_vars,dBasis,Module.Basis.baseChange_apply]
    rfl
  exact LinearMap.congr_fun he x

end
end CharTwo.Canonical.Ambient
