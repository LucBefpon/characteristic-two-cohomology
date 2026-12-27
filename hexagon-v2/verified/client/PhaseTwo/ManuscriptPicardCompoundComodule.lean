import PhaseTwo.ManuscriptPicardCompoundTrace

/-!
# From matrices of regular functions to rational representations

A multiplicative matrix on the group gives a right comodule
with the prescribed matrix coefficients, including after extension
to nonreduced test algebras.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Compound

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct Module
variable {K A R ι V : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] {G : AffineGroup K A}

structure Multiplicative (G : AffineGroup K A) (M : Matrix ι ι A) : Prop where
  counit : M.map G.ε.toRingHom = 1
  coproduct : M.map G.Δ.toRingHom =
    M.map (includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom *
    M.map (includeRight : A →ₐ[K] A ⊗[K] A).toRingHom

theorem Multiplicative.entry {M : Matrix ι ι A} (h : Multiplicative G M) (i j : ι) :
    G.Δ (M i j) = ∑ k, M i k ⊗ₜ[K] M k j := by
  have he := congrArg (fun m : Matrix ι ι (A ⊗[K] A) => m i j) h.coproduct
  simp only [Matrix.mul_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    includeLeft_apply,includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul] at he
  exact he

theorem Multiplicative.compound {M : Matrix ι ι A} (h : Multiplicative G M) (k : ℕ) :
    Multiplicative G (matrix k M) := by
  constructor
  · rw [← natural,h.counit,unit]
  rw [← natural,h.coproduct,multiply,natural,natural]

variable (b : Module.Basis ι K V)

theorem of_representation (ρ : G.Representation V) :
    Multiplicative G (ρ.pointMatrix b A G.generic) := by
  constructor
  · ext i j
    exact ρ.entry_counit b i j
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    includeLeft_apply,includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]
  exact ρ.entry_comul b i j

def coaction (M : Matrix ι ι A) : V →ₗ[K] V ⊗[K] A :=
  b.constr K (fun j => ∑ i, b i ⊗ₜ[K] M i j)

omit [DecidableEq ι] in
theorem coaction_basis (M : Matrix ι ι A) (j : ι) :
    coaction b M (b j) = ∑ i, b i ⊗ₜ[K] M i j := b.constr_basis _ _ _

variable {M : Matrix ι ι A}

def represent (h : Multiplicative G M) : G.Representation V where
  coact := coaction b M
  counit v := by
    have hc (i j : ι) : G.ε (M i j) = (1 : Matrix ι ι K) i j :=
      congrArg (fun m : Matrix ι ι K => m i j) h.counit
    have h₁ : (Bar.FiniteGroup.slice G.ε.toLinearMap).comp (coaction b M) = LinearMap.id := by
      apply b.ext
      intro j
      simp [coaction_basis,Bar.FiniteGroup.slice_simple,hc,Matrix.one_apply,ite_smul]
    exact DFunLike.congr_fun h₁ v
  coassoc v := by
    have h₁ : (TensorProduct.map (coaction b M) LinearMap.id).comp (coaction b M) =
        (TensorProduct.assoc K V A A).symm.toLinearMap.comp
          ((TensorProduct.map LinearMap.id G.Δ.toLinearMap).comp (coaction b M)) := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply,coaction_basis,map_sum,TensorProduct.map_tmul,
        LinearMap.id_apply,AlgHom.toLinearMap_apply,h.entry,TensorProduct.sum_tmul,
        TensorProduct.tmul_sum,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul]
      rw [Finset.sum_comm]
    exact DFunLike.congr_fun h₁ v

theorem represent_matrix (h : Multiplicative G M) (x : G.Point R) :
    (represent b h).pointMatrix b R x = M.map x.eval := by
  ext i j
  rw [Representation.pointMatrix_apply,Representation.entry]
  change x.eval (CharTwo.slice (b.coord i) (coaction b M (b j))) = _
  simp [coaction_basis,slice_tmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_smul]

end Compound

end PhaseTwo.ManuscriptPicard.Unipotent
