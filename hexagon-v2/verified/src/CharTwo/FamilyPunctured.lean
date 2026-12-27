import CharTwo.FamilyFlat
import CharTwo.FamilyUnit

/-!
# Comparison over every algebra on the punctured line

The restriction sends a constant Tate class to the class of its fixed
representative. The parameter times the differential on cochains is
exactly the transfer, as a map after scalar extension.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]


variable (G : AffineGroup K A)

theorem relative_constant (x : A) :
    Polynomial.X (R := K) • G.relativeComplex.d (constant K (adic G.m) x) =
      constant K (adic G.m) (x + G.σ x) := by
  let := G.coordinate_char
  rw [Increasing.polynomial_X,map_add]
  change t K (adic G.m) * G.inversionTangent.operator K _ = _
  rw [Symbol.Tangent.multiply_operator]
  apply congrArg (_ + ·)
  unfold constant Symbol.Tangent.involution mon
  exact (G.inversionTangent.preserves K).reesMap_incl _ _

def relativeCycle (a : fixedRing G.σ.toRingHom) : G.relativeComplex.cycles := by
  letI := G.coordinate_char
  refine ⟨constant K (adic G.m) a.val,(G.inversionTangent.cycle_iff K _).mpr ?_⟩
  intro i
  rw [constant_val,AddMonoidAlgebra.coeff_single]
  by_cases hi : i = 0
  · subst i
    rw [Finsupp.single_eq_same]
    exact a.property
  rw [Finsupp.single_eq_of_ne hi,map_zero]

theorem relativeCycle_val (a : fixedRing G.σ.toRingHom) :
    (G.relativeCycle a).val = constant K (adic G.m) a.val := rfl

variable (C : Type*) [CommRing C] [Algebra K C] [Algebra (Polynomial K) C]
  [IsScalarTower K (Polynomial K) C]
  (u : IsUnit (algebraMap (Polynomial K) C Polynomial.X))

def puncturedAdic : C ⊗[K] A ≃ₐ[C] C ⊗[Polynomial K] G.adicRees :=
  punctured K (adic G.m) C u

theorem puncturedAdic_d (c : C) (x : A) :
    algebraMap (Polynomial K) C Polynomial.X •
      (G.relativeComplex.change C).d (G.puncturedAdic C u (c ⊗ₜ[K] x)) =
    G.puncturedAdic C u (c ⊗ₜ[K] (x + G.σ x)) := by
  rw [puncturedAdic,punctured_tmul,punctured_tmul,Periodic.change_tmul,
    TensorProduct.smul_tmul',← G.relative_constant,← TensorProduct.smul_tmul]
  rw [Algebra.smul_def (R := Polynomial K) (A := C),smul_eq_mul]

theorem puncturedAdic_transfer (y : C ⊗[K] A) :
    algebraMap (Polynomial K) C Polynomial.X •
      (G.relativeComplex.change C).d (G.puncturedAdic C u y) =
    G.puncturedAdic C u (y + Algebra.TensorProduct.map (AlgHom.id C C) G.σ y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,smul_add,hx,hy,← map_add,
      map_add (Algebra.TensorProduct.map (AlgHom.id C C) G.σ),add_add_add_comm]
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,← TensorProduct.tmul_add,puncturedAdic_d]

variable {G} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)

theorem relativeComparison_constant (a : fixedRing G.σ.toRingHom) :
    h.relativeComparison (G.relativeComplex.cls (G.relativeCycle a)) =
      constant K G.F (Symbol.cls G.σ.toRingHom a) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  rw [relativeComparison_class,constant_val,AddMonoidAlgebra.coeff_single]
  have he := G.cycleCoefficient_val (G.relativeCycle a) i
  rw [G.relativeCycle_val,constant_val,AddMonoidAlgebra.coeff_single] at he
  by_cases hi : i = 0
  · subst i
    rw [Finsupp.single_eq_same] at he ⊢
    exact congrArg (Symbol.cls _) (Subtype.ext he)
  rw [Finsupp.single_eq_of_ne hi] at he ⊢
  exact (congrArg (Symbol.cls _) (show G.cycleCoefficient _ _ = 0 from Subtype.ext he)).trans
    (map_zero _)

def puncturedHomology : C ⊗[K] G.T ≃ₐ[C] (G.relativeComplex.change C).H :=
  (punctured K G.F C u).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) h.relativeComparison.symm).trans
      (h.relativeAfter C))

theorem puncturedHomology_class (c : C) (a : fixedRing G.σ.toRingHom) :
    h.puncturedHomology C u (c ⊗ₜ[K] Symbol.cls G.σ.toRingHom a) =
      c • (G.relativeComplex.change C).cls (G.relativeComplex.includeCycle C (G.relativeCycle a)) := by
  rw [puncturedHomology,AlgEquiv.trans_apply,punctured_tmul,← h.relativeComparison_constant,
    AlgEquiv.trans_apply,← Periodic.canonical_tmul]
  change _ = h.relativeAfter C (c ⊗ₜ[Polynomial K] G.relativeComplex.cls (G.relativeCycle a))
  apply congrArg (h.relativeAfter C)
  exact (Algebra.TensorProduct.map_tmul (AlgHom.id C C) h.relativeComparison.symm.toAlgHom
    c _).trans (congrArg (fun x => c ⊗ₜ[Polynomial K] x) (h.relativeComparison.symm_apply_apply _))

end Reductive
end
end CharTwo.AffineGroup
