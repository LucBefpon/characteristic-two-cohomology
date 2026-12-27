import PhaseTwo.ABReviewSymbol

/-! # Unconditional uniqueness among arbitrary algebra maps -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CharP K 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}


omit [CharP K 2] [Algebra.FiniteType K B] in
theorem self_levi (red : G.Reductive) :
    IsLevi ((Hom.id G).scalarExtension (AlgebraicClosure K)) := by
  let E := AlgebraicClosure K
  apply isLevi_of_centralizer (red.extendField E)
    (closed_scalar E (ι := Hom.id G) (fun x => ⟨x,rfl⟩))
    (Torus.trivial (G.extendField E))
  apply Subgroup.ext
  intro x
  constructor
  · intro _
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t,rfl⟩
    change 1 * x = x * 1
    rw [one_mul,mul_one]
  intro _
  refine ⟨x,(G.restrictPoint E E).injective ?_⟩
  rw [Hom.scalarExtension_point]
  rfl

/-- Bijectivity follows from a multiplicative, equivariant lift of symbols.
This is stronger than uniqueness in the class of algebra isomorphisms. -/
theorem splitting_iff (red : G.Reductive) (f : G.FirstExt →ₐ[K] G.T) :
    (G.extAction.Equivariant G.tateAction f ∧
      HasSymbol red f (AlgHom.id K G.FirstExt)) ↔ f = (splitting red).toAlgHom := by
  have h := unique_restriction red red (self_levi red) f
  rw [Hom.pullExt_id,Hom.pullT_id,AlgHom.id_comp] at h
  exact h

theorem splitting_bijective (red : G.Reductive) (f : G.FirstExt →ₐ[K] G.T)
    (he : G.extAction.Equivariant G.tateAction f)
    (hs : HasSymbol red f (AlgHom.id K G.FirstExt)) : Function.Bijective f := by
  rw [(splitting_iff red f).mp ⟨he,hs⟩]
  exact (splitting red).bijective


end
end PhaseTwo.ABReview
