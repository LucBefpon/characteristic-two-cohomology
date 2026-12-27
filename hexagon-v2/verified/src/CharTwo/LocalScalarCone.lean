import CharTwo.ScalarCone
import CharTwo.CupInvariant

/-!
# Descent of the image of first-kernel cohomology

Over an arbitrary test algebra for the extended field, conjugation on tangent
vectors restricts to the original conjugation. Hence the comparison of the
reduced cones transports infinitesimal invariants even for nonreduced test
algebras. Descent of the linear image then applies to the actual bar evaluation.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] {R : Type}
    [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

omit [IsScalarTower K L R] in
theorem restrict_conv {u v : A →ₗ[K] R} {U V : L ⊗[K] A →ₗ[L] R}
    (hu : ∀ a, U ((1 : L) ⊗ₜ[K] a) = u a)
    (hv : ∀ a, V ((1 : L) ⊗ₜ[K] a) = v a) (a : A) :
    (G.extendField L).conv U V ((1 : L) ⊗ₜ[K] a) = G.conv u v a := by
  rw [conv_apply,conv_apply,G.extendField_Δ]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,map_add,ht,hs]
  | tmul b c => rw [Scalar.tensor_tmul,pair_tmul,pair_tmul,hu,hv]

theorem restrict_adj (g : (G.extendField L).Point R)
    {v : A →ₗ[K] R} {V : L ⊗[K] A →ₗ[L] R}
    (hv : ∀ a, V ((1 : L) ⊗ₜ[K] a) = v a) (a : A) :
    (G.extendField L).adj g V ((1 : L) ⊗ₜ[K] a) = G.adj (G.restrictPoint L R g) v a := by
  rw [adj,adj,← map_inv]
  exact G.restrict_conv L (G.restrict_conv L (fun _ => rfl) hv) (fun _ => rfl) a

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] (s : G.Smooth)
    [IsReduced (L ⊗[K] G.Cone)]

theorem scalarCone_vector (p : (G.extendField L).Cone →ₐ[L] R) (a : A) :
    (G.extendField L).vector (p.comp (G.extendField L).polyD.restrict) ((1 : L) ⊗ₜ[K] a) =
      G.vector (((G.scalarCone_extends L s).point p).comp G.polyD.restrict) a := by
  rw [vector_apply,vector_apply,AlgHom.comp_apply,AlgHom.comp_apply,
    Scalar.Extends.point_apply,G.scalarCone_restrict,G.scalarQ_linear]
  rfl

theorem scalarCone_point (p : (G.extendField L).Cone →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarCone_extends L s).point (((G.extendField L).coneAction (s.extendField L)).point p g) =
      (G.coneAction s).point ((G.scalarCone_extends L s).point p) (G.restrictPoint L R g) := by
  suffices h : ((G.scalarCone_extends L s).point
      (((G.extendField L).coneAction (s.extendField L)).point p g)).comp G.polyD.restrict =
    ((G.coneAction s).point ((G.scalarCone_extends L s).point p)
      (G.restrictPoint L R g)).comp G.polyD.restrict by
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective z
    exact DFunLike.congr_fun h x
  apply G.vector_injective
  apply LinearMap.ext
  intro a
  rw [← G.scalarCone_vector L s,cone_point,cone_point]
  exact G.restrict_adj L g (G.scalarCone_vector L s p) a

theorem scalarCone_first {y : G.Cone} (hy : y ∈ (G.coneAction s).firstInvariants) :
    G.scalarCone L s y ∈ ((G.extendField L).coneAction (s.extendField L)).firstInvariants :=
  scalar_first (G.scalarCone_extends L s) _ _ (fun _ _ _ _ _ => G.scalarCone_point L s) hy

theorem evalH_surjective_descend (s : G.Smooth) (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [IsReduced (L ⊗[K] G.Cone)]
    (h : Function.Surjective ((G.extendField L).evalHFirst (s.extendField L))) :
    Function.Surjective (G.evalHFirst s) :=
  scalar_surjective (G.scalarCone_extends L s) _ _ (G.scalarH_extends L s)
    _ _ (fun x => (G.scalarCone_eval L s x).symm) (fun _ => G.scalarCone_first L s) h

end
end CharTwo.AffineGroup
