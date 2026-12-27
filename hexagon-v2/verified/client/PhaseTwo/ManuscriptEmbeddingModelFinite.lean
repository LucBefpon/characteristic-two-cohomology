import PhaseTwo.ManuscriptEmbeddingLiftCover

/-!
# Finiteness of normalization for the homogeneous coordinate domain
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain S] [IsAlgClosed K] [CharP K 2]

attribute [local instance] FractionRing.liftAlgebra

include K in
theorem finite_via_cover {P : Type} [CommRing P] [IsDomain P] [Algebra K P]
    [Algebra.FiniteType K P] [IsIntegrallyClosed P]
    (j : P →ₐ[K] S) (hj : Function.Injective j) (hm : j.toRingHom.Finite) :
    Module.Finite S (integralClosure S (FractionRing S)) := by
  let := j.toRingHom.toAlgebra
  let : Module.IsTorsionFree P S := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  let : Module.Finite P S := hm
  let := CharP.of_ringHom_of_ne_zero (algebraMap K P) 2 (by decide)
  let L := FractionRing S
  let C := integralClosure S L
  let : Algebra.IsIntegral P S := Algebra.IsIntegral.of_finite P S
  let : Algebra.IsIntegral P C := Algebra.IsIntegral.trans S
  let i : C →ₐ[P] L := C.val.restrictScalars P
  have hf : Module.Finite P C := Normalization.finite_in_field K (FractionRing P) i
  exact Module.Finite.of_restrictScalars_finite P S _

include K in
theorem finite [Algebra.FiniteType K S] :
    Module.Finite S (integralClosure S (FractionRing S)) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K S)
  have he := MvPolynomial.aeval_unique f
  obtain ⟨σ,hσ,w,_,hi,hm⟩ := Vertex.Normalize.normalize (f ∘ MvPolynomial.X)
    (⊤ : Submodule K S) (fun i => Submodule.mem_top) (by rwa [← he])
  exact finite_via_cover (MvPolynomial.aeval w) hi hm

end
end PhaseTwo.ManuscriptEmbedding.Model
