import CharTwo.TowerGroup
import CharTwo.ScalarCone
import CharTwo.ScalarInvolution

/-!
# Compatibility on polynomial functions and both reduced loci

No assumption on the geometric reducedness of either locus is needed
for these identities. The polynomial calculation uses the constant
and linear functions to avoid choosing compatible Lie bases.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem tower_involutions (x : G.Involutions) :
    (G.towerIso L M).hom.pullI ((G.extendField L).scalarI M (G.scalarI L x)) = G.scalarI M x := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ x
  rw [scalarI_restrict,scalarI_restrict,scalarI_restrict,Hom.pullI_restrict]
  apply congrArg (Inversion.restrict (G.extendField M).σ)
  change (G.towerIso L M).hom.pull ((1 : M) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] a)) = _
  rw [towerIso_pull,one_smul]
  rfl

variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [CharP M 2] (s : G.Smooth)

theorem tower_polynomial (x : G.Q) :
    (G.towerIso L M).hom.pullQ ((G.extendField L).scalarQ M (s.extendField L) (G.scalarQ L s x)) =
      G.scalarQ M s x := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,(G.scalarQ_extends L s).scalar,
      ((G.extendField L).scalarQ_extends M (s.extendField L)).scalar,
      (G.scalarQ_extends M s).scalar,AlgHom.commutes,IsScalarTower.algebraMap_apply K L M]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,G.scalarQ_X,G.scalarQ_X,scalarQ_linear,Hom.pullQ_linearJet]
    congr 2
    change (G.towerIso L M).hom.pull ((1 : M) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] G.coordLift i)) = _
    rw [towerIso_pull,one_smul]
    rfl

theorem tower_cone (x : G.Cone) :
    (G.towerIso L M).hom.pullN
      ((G.extendField L).scalarCone M (s.extendField L) (G.scalarCone L s x)) = G.scalarCone M s x := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective x
  rw [scalarCone_restrict,scalarCone_restrict,scalarCone_restrict,Hom.pullN_restrict,G.tower_polynomial]

end
end CharTwo.AffineGroup

