import CharTwo.VertexMatrixConeLie

/-!
# The tangent image after extension of scalars

The derivations used to describe S-points form exactly the S-module
obtained from the Lie algebra by extension of scalars. Consequently
the matrix tangent space over S is the span of the original matrices
with their entries mapped to S.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] (G : AffineGroup K A)

def scalarTangent (S : Type) [CommRing S] [Algebra K S] :
    G.lie →ₗ[K] G.tangentVectors S where
  toFun v := ⟨G.scalarLie S v, scalarLie_derives v⟩
  map_add' u v := Subtype.ext (LinearMap.ext fun a =>
    map_add (Algebra.ofId K S).toLinearMap (u.val.lin a) (v.val.lin a))
  map_smul' c v := Subtype.ext (LinearMap.ext fun a =>
    map_smul (Algebra.ofId K S).toLinearMap c (v.val.lin a))

def extendTangent (S : Type) [CommRing S] [Algebra K S] :
    S ⊗[K] G.lie →ₗ[S] G.tangentVectors S :=
  LinearMap.liftBaseChange S (G.scalarTangent S)

theorem extendTangent_tmul (s : S) (v : G.lie) :
    G.extendTangent S (s ⊗ₜ[K] v) = s • G.scalarTangent S v :=
  LinearMap.liftBaseChange_tmul _ _ _ _

variable [CharP K 2] [Algebra.FiniteType K A]

theorem extendTangent_coord (x : S ⊗[K] G.lie) (i : G.Index) :
    (G.extendTangent S x).val (G.coordLift i) = (G.lieBasis.baseChange S).repr x i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,Submodule.coe_add,LinearMap.add_apply,hx,hy,map_add,Finsupp.add_apply]
  | tmul s v =>
    rw [extendTangent_tmul,Module.Basis.baseChange_repr_tmul]
    change s * algebraMap K S (v.val.lin _) = _
    rw [G.coordLift_apply,Algebra.smul_def,mul_comm]

theorem tangent_coord_ext {u v : G.tangentVectors S}
    (h : ∀ i, u.val (G.coordLift i) = v.val (G.coordLift i)) : u = v := by
  have he : G.ofVector u.val = G.ofVector v.val :=
    MvPolynomial.algHom_ext fun i => by rw [ofVector_X,ofVector_X,h]
  exact Subtype.ext ((G.vector_ofVector u.property).symm.trans
    ((congrArg G.vector he).trans (G.vector_ofVector v.property)))

theorem extendTangent_bijective : Function.Bijective (G.extendTangent S) := by
  constructor
  · intro x y e
    apply (G.lieBasis.baseChange S).ext_elem
    intro i
    rw [←extendTangent_coord,←extendTangent_coord,e]
  intro u
  let c : G.Index → S := fun i => u.val (G.coordLift i)
  let b := G.lieBasis.baseChange S
  refine ⟨b.equivFun.symm c,G.tangent_coord_ext (fun i => ?_)⟩
  rw [extendTangent_coord]
  exact congrFun (b.equivFun.apply_symm_apply c) i

def tangentBaseChange (S : Type) [CommRing S] [Algebra K S] :
    S ⊗[K] G.lie ≃ₗ[S] G.tangentVectors S :=
  LinearEquiv.ofBijective (G.extendTangent S) G.extendTangent_bijective

namespace Representation
variable {G} (V : G.Representation M) (b : Module.Basis ι K M)

theorem tangentMatrix_baseChange (s : S) (v : G.lie) :
    V.tangentMatrix b S (G.tangentBaseChange S (s ⊗ₜ[K] v)) =
      s • (V.lieMatrix b v).map (algebraMap K S) := by
  change V.tangentMatrix b S (G.extendTangent S _) = _
  rw [extendTangent_tmul,map_smul]
  rfl

theorem tangentImage_span :
    V.tangentImage b S = Submodule.span S
      (Set.range fun v : G.lie => (V.lieMatrix b v).map (algebraMap K S)) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := (G.tangentBaseChange S).surjective v
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
    | tmul s v =>
      rw [V.tangentMatrix_baseChange]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact ⟨G.scalarTangent S v,rfl⟩

end Representation
end
end CharTwo.AffineGroup
