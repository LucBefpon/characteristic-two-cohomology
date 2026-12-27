import PhaseTwo.ManuscriptSubgroupsSpecialize

/-! # Corollary 10.3, a common lift of two embeddings -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

open Algebra.TensorProduct

/-- The common-field argument for dominant maps, with one specified
L-valued point. Compare CharTwo.Vertex.common_point. -/
theorem common_lift [IsDomain A] [IsAlgClosed L] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (x : A →ₐ[K] L) (hf : Function.Injective f) (hx : Function.Injective x) :
    ∃ y : B →ₐ[K] L, y.comp f = x := by
  obtain ⟨E,_,_,q,hq⟩ := Vertex.point_over_zero f hf
  let D := FractionRing A
  let j : D →+* L := IsFractionRing.lift (g := x.toRingHom) hx
  let k : D →+* E := IsFractionRing.lift (g := (q.comp f).toRingHom) hq
  let := j.toAlgebra
  let := k.toAlgebra
  have hl (a : A) : algebraMap D L (algebraMap A D a) = x a :=
    IsFractionRing.lift_algebraMap (g := x.toRingHom) hx a
  have he (a : A) : algebraMap D E (algebraMap A D a) = q (f a) :=
    IsFractionRing.lift_algebraMap (g := (q.comp f).toRingHom) hq a
  let : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A D,hl,AlgHom.commutes]
  let : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A D,he,AlgHom.commutes,AlgHom.commutes]
  let u : E →ₐ[D] L ⊗[D] E := includeRight
  let v : L →ₐ[D] L ⊗[D] E := includeLeft
  let : Nontrivial (L ⊗[D] E) := Vertex.tensor_nontrivial
  apply specialize_lift f x ((u.restrictScalars K).comp q)
  intro a
  change u (q (f a)) = v (x a)
  rw [← he,← hl,u.commutes,v.commutes]

end
end PhaseTwo.ManuscriptSubgroups
