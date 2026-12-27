import PhaseTwo.SquareField

/-! # Universal property of extensions obtained by adjoining square roots -/
namespace PhaseTwo.SquareField
noncomputable section
open CharTwo CharTwo.Extension.TangentAndRees
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K : Type} [Field K] [CharP K 2]
variable (S : Set K)
variable (L : Type) [Field L] [Algebra K L]

theorem exponent (x : generated S) : x^2 ∈ Set.range (algebraMap K (generated S)) := by
  obtain ⟨c,hc,_⟩ := below (generated S) (contains S) x.property
  exact ⟨c,Subtype.ext hc.symm⟩

def lower : generated S →+* K :=
  squareLift (algebraMap K (generated S)) (two_eq_zero_of_algebra (K := K) _)
    (algebraMap K _).injective (exponent S)

theorem lower_apply (x : generated S) :
    algebraMap K (generated S) (lower S x) = x^2 :=
  apply_squareLift _ _ _ _ _

theorem lower_scalar (c : K) : lower S (algebraMap K (generated S) c) = c^2 :=
  squareLift_apply _ _ _ _ _

theorem embedding_unique (i j : generated S →ₐ[K] L) : i = j := by
  apply AlgHom.ext
  intro x
  apply SquarePair.sq_injective K
  rw [← map_pow,← map_pow,← lower_apply,i.commutes,j.commutes]

theorem hasRoots_of_map (i : generated S →ₐ[K] L) : HasRoots S L := by
  intro c hc
  obtain ⟨z,hz⟩ := contains S c hc
  exact ⟨i z,by rw [← map_pow,hz,i.commutes]⟩

theorem universal : Nonempty (generated S →ₐ[K] L) ↔ HasRoots S L := by
  refine ⟨fun ⟨i⟩ => hasRoots_of_map S L i,fun h => ?_⟩
  let f := (algebraMap K L).comp (lower S)
  have hs (c : K) : f (algebraMap K (generated S) c) = algebraMap K L c ^ 2 := by
    rw [RingHom.comp_apply,lower_scalar,map_pow]
  have hv (x : generated S) : ∃ z : L, z^2 = f x := by
    obtain ⟨c,hc,z,hz⟩ := below L h x.property
    have he : algebraMap K (generated S) c = x^2 := Subtype.ext hc.symm
    have hu : lower S x = c := (algebraMap K (generated S)).injective ((lower_apply S x).trans he.symm)
    exact ⟨z,by rw [RingHom.comp_apply,hu,hz]⟩
  obtain ⟨u,_,_⟩ := SquarePair.root_hom f hs hv
  exact ⟨u⟩

theorem minimal (E : IntermediateField K (AlgebraicClosure K)) :
    generated S ≤ E ↔ HasRoots S E := by
  constructor
  · intro h
    exact hasRoots_of_map S E (IntermediateField.inclusion h)
  intro h
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨z,hz⟩ := h c hc
  have e : root c = (z : AlgebraicClosure K) :=
    SquarePair.sq_injective K ((root_sq c).trans (congrArg Subtype.val hz).symm)
  rw [e]
  exact z.property

end
end PhaseTwo.SquareField
