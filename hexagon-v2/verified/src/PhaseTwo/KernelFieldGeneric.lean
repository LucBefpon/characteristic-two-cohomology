import PhaseTwo.KernelFieldTransport
import CharTwo.VertexCommonPoint

/-! # Density is the same for any two realizations of a generic point -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000

open Algebra.TensorProduct
variable {K A B L E : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Field E] [Algebra K E]

/-- A common overfield for two field-valued points above the generic point. -/
theorem common_field [IsDomain B] (p : B →ₐ[K] L) (q : B →ₐ[K] E)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (i : L →ₐ[K] T) (j : E →ₐ[K] T),
      i.comp p = j.comp q := by
  let F := FractionRing B
  let f : F →+* L := IsFractionRing.lift (g := p.toRingHom) hp
  let g : F →+* E := IsFractionRing.lift (g := q.toRingHom) hq
  let := f.toAlgebra
  let := g.toAlgebra
  have hl (b : B) : algebraMap F L (algebraMap B F b) = p b :=
    IsFractionRing.lift_algebraMap (g := p.toRingHom) hp b
  have he (b : B) : algebraMap F E (algebraMap B F b) = q b :=
    IsFractionRing.lift_algebraMap (g := q.toRingHom) hq b
  let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K B F,hl,AlgHom.commutes]
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K B F,he,AlgHom.commutes]
  let u : L →ₐ[F] L ⊗[F] E := includeLeft
  let v : E →ₐ[F] L ⊗[F] E := includeRight
  let : Nontrivial (L ⊗[F] E) := Vertex.tensor_nontrivial
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (L ⊗[F] E)
  let T := (L ⊗[F] E) ⧸ I
  let := Ideal.Quotient.field I
  let π := Ideal.Quotient.mkₐ K I
  refine ⟨T,_,_,π.comp (u.restrictScalars K),π.comp (v.restrictScalars K),?_⟩
  apply AlgHom.ext
  intro b
  change π (u (p b)) = π (v (q b))
  rw [← hl,← he,AlgHom.commutes,AlgHom.commutes]

theorem generic_iff [IsDomain B] (X : G.AlgebraAction B) (p : B →ₐ[K] L) (q : B →ₐ[K] E)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    DenseAt X p ↔ DenseAt X q := by
  obtain ⟨T,t,a,i,j,h⟩ := common_field p q hp hq
  rw [← dense_transport X p i,h,dense_transport]

end
end PhaseTwo.KernelField
