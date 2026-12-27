import CharTwo.VertexMatrixConeCoordinates

/-!
# Linearizing all the polynomial relations of a matrix realization

The tangent ideal is the span of the coefficients of X in the defining
equations of G evaluated at (1 + X m, 1 - X m) modulo X². This is
equality of ideals over the base field, without a Nullstellensatz.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial DualTest
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} [DecidableEq ι]

def firstTerm (m : Matrix ι ι S) : GLPolynomials ι K →ₗ[K] S :=
  (DualTest.slope K S).comp (evalGL (identityPlus m) (identityPlus (-m))).toLinearMap

theorem firstTerm_left (m : Matrix ι ι S) (i j : ι) :
    firstTerm (K := K) m (X (.inl (i,j))) = m i j := by
  rw [firstTerm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evalGL,aeval_X]
  exact congrArg (fun a : Matrix ι ι S => a i j) (slope_identityPlus (K := K) m)

theorem firstTerm_right (m : Matrix ι ι S) (i j : ι) :
    firstTerm (K := K) m (X (.inr (i,j))) = -m i j := by
  rw [firstTerm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evalGL,aeval_X]
  exact congrArg (fun a : Matrix ι ι S => a i j) (slope_identityPlus (K := K) (-m))

theorem firstTerm_C (m : Matrix ι ι S) (c : K) : firstTerm m (C c) = 0 := by
  rw [firstTerm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,C_eq_algebraMap,AlgHom.commutes,
    ←(DualTest.constant K S).commutes c,DualTest.slope_constant]

theorem origin_evalGL (m : Matrix ι ι S) :
    (DualTest.origin K S).comp (evalGL (identityPlus m) (identityPlus (-m))) =
      (Algebra.ofId K S).comp (evalGL (1 : Matrix ι ι K) 1) := by
  apply MvPolynomial.algHom_ext
  have he (n : Matrix ι ι S) (i j : ι) :
      DualTest.origin K S (identityPlus n i j) = algebraMap K S ((1 : Matrix ι ι K) i j) := by
    have hh := congrArg (fun a : Matrix ι ι S => a i j) (origin_identityPlus (K := K) n)
    change DualTest.origin K S (identityPlus n i j) = (1 : Matrix ι ι S) i j at hh
    rw [hh]
    simp only [Matrix.one_apply,apply_ite (algebraMap K S),map_zero,map_one]
  rintro (⟨i,j⟩|⟨i,j⟩) <;>
    rw [AlgHom.comp_apply,AlgHom.comp_apply,evalGL,evalGL,aeval_X,aeval_X]
  · exact he m i j
  exact he (-m) i j

theorem firstTerm_mul (m : Matrix ι ι S) (p q : GLPolynomials ι K) :
    firstTerm m (p*q) =
      evalGL (1 : Matrix ι ι K) 1 p • firstTerm m q +
        evalGL (1 : Matrix ι ι K) 1 q • firstTerm m p := by
  rw [firstTerm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,DualTest.slope_mul,
    ←AlgHom.comp_apply,origin_evalGL,←AlgHom.comp_apply (DualTest.origin K S),origin_evalGL,
    Algebra.smul_def,Algebra.smul_def]
  rfl

def linearPart : GLPolynomials ι K →ₗ[K] MatPoly ι K :=
  firstTerm (variableMatrix ι K)

theorem linearPart_eval (m : Matrix ι ι S) (p : GLPolynomials ι K) :
    evalMatrix m (linearPart p) = firstTerm m p := by
  unfold linearPart
  induction p using MvPolynomial.induction_on with
  | C c => rw [firstTerm_C,firstTerm_C,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p k hp =>
    rw [firstTerm_mul,firstTerm_mul,map_add,map_smul,map_smul,hp]
    rcases k with (⟨i,j⟩|⟨i,j⟩)
    · rw [firstTerm_left,firstTerm_left,variableMatrix,Matrix.of_apply,evalMatrix_X]
    rw [firstTerm_right,firstTerm_right,map_neg,variableMatrix,Matrix.of_apply,evalMatrix_X]

theorem linearPart_homogeneous (p : GLPolynomials ι K) : (linearPart p).IsHomogeneous 1 := by
  let H := homogeneousSubmodule (ι × ι) K 1
  rw [←mem_homogeneousSubmodule]
  change firstTerm (variableMatrix ι K) p ∈ H
  induction p using MvPolynomial.induction_on with
  | C c => rw [firstTerm_C]; exact H.zero_mem
  | add p q hp hq => rw [map_add]; exact H.add_mem hp hq
  | mul_X p k hp =>
    rw [firstTerm_mul]
    refine H.add_mem (H.smul_mem _ ?_) (H.smul_mem _ hp)
    rcases k with (⟨i,j⟩|⟨i,j⟩)
    · rw [firstTerm_left]
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K _)
    rw [firstTerm_right]
    exact H.neg_mem ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K _))

variable (V : G.Representation M) (b : Module.Basis ι K M)

def linearRelations : Ideal (MatPoly ι K) :=
  Ideal.span (linearPart '' (RingHom.ker (V.glCoordinates b).toRingHom : Set (GLPolynomials ι K)))

variable [Fintype ι]

theorem origin_relation {p : GLPolynomials ι K} (hp : V.glCoordinates b p = 0)
    (m : Matrix ι ι S) :
    DualTest.origin K S (evalGL (identityPlus m) (identityPlus (-m)) p) = 0 := by
  have e := V.point_coordinates b (1 : G.Point K)
  rw [inv_one,map_one] at e
  rw [←AlgHom.comp_apply,origin_evalGL,←e,AlgHom.comp_apply,AlgHom.comp_apply,hp,map_zero,map_zero]

namespace ClosedInGL
variable {V b} (h : V.ClosedInGL b)
include h

theorem linearRelations_iff (m : Matrix ι ι S) :
    V.linearRelations b ≤ RingHom.ker (evalMatrix (K := K) m).toRingHom ↔ m ∈ V.tangentImage b S := by
  rw [linearRelations,Ideal.span_le,h.tangent_equations]
  constructor
  · intro he p hp
    have hz : evalMatrix m (linearPart p) = 0 := he ⟨p,hp,rfl⟩
    rw [linearPart_eval] at hz
    change evalGL (identityPlus m) (identityPlus (-m)) p = 0
    apply dualTest_ext (K := K)
    · rw [map_zero]
      exact V.origin_relation b hp m
    rw [map_zero]
    exact hz
  rintro he _ ⟨p,hp,rfl⟩
  change evalMatrix m (linearPart p) = 0
  have hz : evalGL (identityPlus m) (identityPlus (-m)) p = 0 := he hp
  rw [linearPart_eval,firstTerm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hz,map_zero]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem tangent_ideal :
    RingHom.ker (V.tangentRestriction b).toRingHom = V.linearRelations b := by
  have eq (I : Ideal (MatPoly ι K)) :
      RingHom.ker (V.tangentRestriction b).toRingHom ≤ I ↔ V.linearRelations b ≤ I := by
    let p := Ideal.Quotient.mkₐ K I
    have hp : RingHom.ker p.toRingHom = I := Ideal.Quotient.mkₐ_ker K I
    rw [←hp,evalMatrix_unique p,h.faithful.tangent_kernel,h.linearRelations_iff]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
