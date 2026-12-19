import CharTwo.VertexMatrixConeInvolutions

/-!
# A polynomial criterion for vanishing in commutator directions

The derivation on ambient matrix coordinates takes the generic
matrix Z to [v,Z]. It descends to the reduced nullcone and agrees
there with the differential of the group action. This gives an
equivalent test on all reduced algebras, even over a finite field.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)
    [Fintype ι] [DecidableEq ι]

def commutatorAt (v : G.lie) (m : Matrix ι ι S) : Matrix ι ι S :=
  (V.lieMatrix b v).map (algebraMap K S) * m - m * (V.lieMatrix b v).map (algebraMap K S)

def commutatorDeriv (v : G.lie) : Derivation K (MatPoly ι K) (MatPoly ι K) :=
  mkDerivation K (fun k => V.commutatorAt b v (variableMatrix ι K) k.1 k.2)

omit [DecidableEq ι] in
theorem commutatorDeriv_X (v : G.lie) (i j : ι) :
    V.commutatorDeriv b v (X (i,j)) = V.commutatorAt b v (variableMatrix ι K) i j :=
  mkDerivation_X _ _ _

omit [DecidableEq ι] in
theorem commutatorDeriv_eval (v : G.lie) (m : Matrix ι ι S) (i j : ι) :
    evalMatrix m (V.commutatorDeriv b v (X (i,j))) = V.commutatorAt b v m i j := by
  rw [commutatorDeriv_X]
  simp only [commutatorAt,Matrix.sub_apply,Matrix.mul_apply,Matrix.map_apply,
    variableMatrix,Matrix.of_apply,map_sub,map_sum,map_mul,AlgHom.commutes,evalMatrix_X]

open Symbol.Jets in
/-- The matrix m + X n modulo X². -/
def lineMatrix (m n : Matrix ι ι S) : Matrix ι ι (Trunc S 2) :=
  m.map (algebraMap S (Trunc S 2)) + DualTest.epsilon S • n.map (algebraMap S (Trunc S 2))

omit [Fintype ι] [DecidableEq ι] in
theorem lineMatrix_apply (m n : Matrix ι ι S) (i j : ι) :
    lineMatrix m n i j = Symbol.Jets.cut K 2
      (Polynomial.C (m i j) + Polynomial.X * Polynomial.C (n i j)) := by
  rw [map_add,map_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem lineMatrix_origin (m n : Matrix ι ι S) :
    (DualTest.origin K S).comp (evalMatrix (lineMatrix m n)) = evalMatrix m := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [AlgHom.comp_apply,evalMatrix_X,evalMatrix_X,lineMatrix_apply (K := K),
    DualTest.origin_cut,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,
    add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem lineMatrix_slope (m n : Matrix ι ι S) (i j : ι) :
    DualTest.slope K S (lineMatrix m n i j) = n i j := by
  rw [lineMatrix_apply (K := K),DualTest.slope_cut,Polynomial.coeff_add,Polynomial.coeff_C,
    ite_eq_right one_ne_zero,zero_add,Polynomial.coeff_X_mul _ 0,Polynomial.coeff_C_zero]

omit [DecidableEq ι] in
theorem commutator_directional (v : G.lie) (m : Matrix ι ι S) (p : MatPoly ι K) :
    evalMatrix m (V.commutatorDeriv b v p) =
      DualTest.slope K S (evalMatrix (lineMatrix m (V.commutatorAt b v m)) p) := by
  have hx (k : ι × ι) : evalMatrix m (V.commutatorDeriv b v (X k)) =
      DualTest.slope K S (evalMatrix (K := K) (lineMatrix m (V.commutatorAt b v m)) (X k)) := by
    obtain ⟨i,j⟩ := k
    rw [commutatorDeriv_eval,evalMatrix_X,lineMatrix_slope]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,Derivation.map_algebraMap,map_zero,AlgHom.commutes,
      ←(DualTest.constant K S).commutes c,DualTest.slope_constant]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,hx,
      map_mul,DualTest.slope_mul,←AlgHom.comp_apply,lineMatrix_origin,
      ←AlgHom.comp_apply (DualTest.origin K S),lineMatrix_origin]

variable [CharP K 2] [Algebra.FiniteType K A]

omit [DecidableEq ι] in
theorem commutator_tangent_X (v : G.lie) (k : ι × ι) :
    V.tangentRestriction b (V.commutatorDeriv b v (X k)) =
      G.adjoint.deriv v (V.tangentRestriction b (X k)) := by
  obtain ⟨i,j⟩ := k
  rw [tangentRestriction,commutatorDeriv_eval,evalMatrix_X]
  have e : V.commutatorAt b v (V.genericTangent b) =
      (V.genericTangent b).map (G.adjoint.deriv v) := by
    rw [genericTangent_derivative,commutatorAt,sub_eq_add_neg,sub_eq_add_neg,
      neg_eq_of_add_eq_zero_left (twice K _),neg_eq_of_add_eq_zero_left (twice K _),add_comm]
  rw [e,Matrix.map_apply]

omit [DecidableEq ι] in
theorem commutator_tangent (v : G.lie) (p : MatPoly ι K) :
    V.tangentRestriction b (V.commutatorDeriv b v p) =
      G.adjoint.deriv v (V.tangentRestriction b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,Derivation.map_algebraMap,map_zero,AlgHom.commutes,Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,
      commutator_tangent_X,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]

namespace ClosedInGL
variable {V b} (h : V.ClosedInGL b) (s : G.Smooth)
include h

theorem commutator_cone (v : G.lie) (p : MatPoly ι K) :
    V.matrixQuotient b (V.commutatorDeriv b v p) = (h.matrixAction s).deriv v (V.matrixQuotient b p) := by
  apply h.coneRingEquiv.injective
  have e := AlgebraAction.Equivariant.on_deriv (h.matrix_equivariant s) v (V.matrixQuotient b p)
  simp only [AlgEquiv.coe_toAlgHom] at e
  rw [←e,coneRingEquiv_mk,coneRingEquiv_mk,matrixToCone,AlgHom.comp_apply,AlgHom.comp_apply,
    commutator_tangent,AlgebraAction.Equivariant.on_deriv (G.cone_equivariant s)]

include s in
theorem invariant_polynomial (p : MatPoly ι K) :
    V.matrixQuotient b p ∈ V.matrixInvariants b (V.universalMatrix b) ↔
      ∀ v : G.lie, V.commutatorDeriv b v p ∈ (V.nullIdeal b).radical := by
  rw [h.matrix_lie_invariants s]
  change (∀ v, (h.matrixAction s).deriv v (V.matrixQuotient b p) = 0) ↔ _
  exact forall_congr' fun v => by
    rw [←h.commutator_cone]
    exact Ideal.Quotient.eq_zero_iff_mem

include s in
theorem invariant_directional (p : MatPoly ι K) :
    V.matrixQuotient b p ∈ V.matrixInvariants b (V.universalMatrix b) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] [IsReduced S] (m : Matrix ι ι S),
        m ∈ V.tangentImage b S → m^2 = 0 →
          ∀ v : G.lie, evalMatrix m (V.commutatorDeriv b v p) = 0 := by
  rw [h.invariant_polynomial s]
  constructor
  · intro hq S _ _ _ m hm he v
    exact radical_le_ker _ _ inferInstance ((h.null_ideal_iff m).mpr ⟨hm,he⟩) (hq v)
  intro hq v
  let := reduced_quotient (V.nullIdeal b)
  have eu : evalMatrix (K := K) (V.universalMatrix b) = V.matrixQuotient b :=
    (evalMatrix_unique _).symm
  have hu : V.nullIdeal b ≤ RingHom.ker (evalMatrix (K := K) (V.universalMatrix b)) := by
    rw [eu]
    exact fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hx)
  obtain ⟨hm,he⟩ := (h.null_ideal_iff _).mp hu
  have hz := hq _ _ hm he v
  rw [eu] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

include s in
theorem invariant_commutator (p : MatPoly ι K) :
    V.matrixQuotient b p ∈ V.matrixInvariants b (V.universalMatrix b) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] [IsReduced S] (m : Matrix ι ι S),
        m ∈ V.tangentImage b S → m^2 = 0 →
          ∀ v : G.lie, DualTest.slope K S
            (evalMatrix (lineMatrix m (V.commutatorAt b v m)) p) = 0 := by
  rw [h.invariant_directional s]
  simp only [commutator_directional]

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
