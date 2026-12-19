import CharTwo.VertexMatrixConeTangent

/-!
# The restricted square, bracket and adjoint action in matrices

These are identities in matrix algebras, including for scalar-valued
distributions with coefficients in nonreduced test rings. The point
action used for the coordinate algebra is conjugation by g inverse.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

theorem lie_derives (v : G.lie) : DerivesAt (1 : G.Point K) v.val.lin := v.property

theorem scalarLie_derives (v : G.lie) : DerivesAt (1 : G.Point S) (G.scalarLie S v) := by
  intro a b
  simp only [scalarLie,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    Algebra.ofId_apply,Point.one_eval,v.property a b,map_add,map_mul]

namespace Representation
variable (V : G.Representation M) (b : Module.Basis ι K M)

def lieMatrix : G.lie →ₗ[K] Matrix ι ι K :=
  (V.matrixOf b).comp ((Dual.equiv G).toLinearMap.comp G.lie.subtype)

theorem lieMatrix_apply (v : G.lie) : V.lieMatrix b v = V.matrixOf b v.val.lin := rfl

theorem matrixOf_scalarLie (v : G.lie) :
    V.matrixOf b (G.scalarLie S v) = (V.lieMatrix b v).map (algebraMap K S) := rfl

variable [Fintype ι]

theorem FaithfulOnTests.lie_injective {V : G.Representation M} (h : V.FaithfulOnTests) :
    Function.Injective (V.lieMatrix b) := by
  intro v w e
  exact Subtype.ext ((Dual.equiv G).injective
    (h.tangent_ext b (lie_derives v) (lie_derives w) e))

theorem matrixOf_conjugate [DecidableEq ι] (g : G.Point S) (v : A →ₗ[K] S) :
    V.matrixOf b (G.adj g v) =
      (V.pointMatrix b S g)⁻¹ * V.matrixOf b v * V.pointMatrix b S g := by
  rw [←pointMatrix_inv]
  exact V.matrixOf_adj b g v

theorem lieMatrix_toMatrix [DecidableEq ι] (v : G.lie) :
    V.lieMatrix b v = LinearMap.toMatrix b b (V.action v.val) := by
  apply Matrix.ext
  intro i j
  rw [lieMatrix_apply,matrixOf_apply,entry,coeff_eval,LinearMap.toMatrix_apply,
    Module.Basis.coord_apply]

variable [CharP K 2]

theorem lieMatrix_bracket (v w : G.lie) :
    V.lieMatrix b ⟨v.val*w.val + w.val*v.val,lie_bracket v.property w.property⟩ =
      V.lieMatrix b v * V.lieMatrix b w - V.lieMatrix b w * V.lieMatrix b v := by
  simp only [lieMatrix_apply,Dual.lin_add,Dual.lin_mul,map_add,matrixOf_conv]
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice K _)]

theorem adjoint_slope_matrix (v : G.lie) (L : A →ₗ[K] S) :
    V.matrixOf b ((G.slope v).comp (G.adj (G.input S)
       ((includeLeft (B := A)).toLinearMap.comp L))) =
      V.matrixOf b L * (V.lieMatrix b v).map (algebraMap K S) -
        (V.lieMatrix b v).map (algebraMap K S) * V.matrixOf b L := by
  rw [adj_slope,map_add,matrixOf_conv,matrixOf_conv,matrixOf_scalarLie,sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (twice K _)]

variable [DecidableEq ι]

theorem lieMatrix_rsq (v : G.lie) :
    V.lieMatrix b (G.rsq v) = V.lieMatrix b v ^ 2 := by
  rw [sq]
  exact V.matrixOf_conv b v.val.lin v.val.lin

theorem FaithfulOnTests.rsq_zero_iff {V : G.Representation M} (h : V.FaithfulOnTests)
    (v : G.lie) : G.rsq v = 0 ↔ V.lieMatrix b v ^ 2 = 0 := by
  rw [←lieMatrix_rsq,map_eq_zero_iff _ (h.lie_injective b)]

end Representation

variable [CharP K 2] [Algebra.FiniteType K A]

theorem DerivesAt.restricted_square {v : A →ₗ[K] S} (h : DerivesAt (1 : G.Point S) v) :
    DerivesAt (1 : G.Point S) (G.conv v v) := by
  have hsmul (k : K) (x : G.Q) : G.polyD.d (k • x) = k • G.polyD.d x :=
    map_smul G.polyD.d.toLinearMap k x
  rw [←G.vector_ofVector h]
  intro a b
  rw [←G.vector_square,←G.vector_square,←G.vector_square,G.linearJet_product,
    map_add,hsmul,hsmul,map_add,map_smul,map_smul,Point.one_eval,Point.one_eval,
    Algebra.smul_def,Algebra.smul_def]

def tangentSquare (v : G.tangentVectors S) : G.tangentVectors S :=
  ⟨G.conv v.val v.val,DerivesAt.restricted_square v.property⟩

namespace Representation
variable (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι] [DecidableEq ι]

theorem tangentMatrix_square (v : G.tangentVectors S) :
    V.tangentMatrix b S (tangentSquare v) = V.tangentMatrix b S v ^ 2 := by
  rw [sq]
  exact V.matrixOf_conv b v.val v.val

theorem tangentImage_square {m : Matrix ι ι S} (hm : m ∈ V.tangentImage b S) :
    m^2 ∈ V.tangentImage b S := by
  obtain ⟨v,rfl⟩ := hm
  exact ⟨_,V.tangentMatrix_square b v⟩

theorem FaithfulOnTests.square_zero_iff {V : G.Representation M} (h : V.FaithfulOnTests)
    {v : A →ₗ[K] S} (hv : DerivesAt (1 : G.Point S) v) :
    G.conv v v = 0 ↔ V.matrixOf b v ^ 2 = 0 := by
  rw [sq,←matrixOf_conv]
  constructor
  · intro he
    rw [he,map_zero]
  intro he
  exact h.tangent_ext b hv.restricted_square (G.tangentVectors S).zero_mem
    (he.trans (map_zero _).symm)

end Representation
end
end CharTwo.AffineGroup
