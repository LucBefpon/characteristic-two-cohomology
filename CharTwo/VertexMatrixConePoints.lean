import CharTwo.VertexMatrixConePolynomials

/-!
# The reduced matrix nullcone on all reduced test algebras

The coordinate map, its injectivity and its conjugation formula make
sense on arbitrary algebras. For reduced algebras the image is precisely
the square-zero locus in the tangent image.
-/
namespace CharTwo.AffineGroup.Representation
noncomputable section
set_option autoImplicit false

variable {K A M S T ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup M] [Module K M]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)

def coneMatrix (p : G.Cone →ₐ[K] S) : Matrix ι ι S :=
  V.matrixOf b (G.vector (p.comp G.polyD.restrict))

theorem coneMatrix_apply (p : G.Cone →ₐ[K] S) (i j : ι) :
    V.coneMatrix b p i j = p (G.polyD.restrict (G.linearJet (V.entry b i j))) := rfl

theorem coneMatrix_map (f : S →ₐ[K] T) (p : G.Cone →ₐ[K] S) :
    V.coneMatrix b (f.comp p) = (V.coneMatrix b p).map f := rfl

theorem coneMatrix_mem (p : G.Cone →ₐ[K] S) : V.coneMatrix b p ∈ V.tangentImage b S :=
  ⟨G.tangentPoints S (p.comp G.polyD.restrict),rfl⟩

variable [Fintype ι]

theorem FaithfulOnTests.cone_injective {V : G.Representation M} (h : V.FaithfulOnTests) :
    Function.Injective (V.coneMatrix b (S := S)) := by
  intro p q e
  have he : p.comp G.polyD.restrict = q.comp G.polyD.restrict :=
    G.vector_injective (h.tangent_ext b (G.vector_derives _) (G.vector_derives _) e)
  apply AlgHom.ext
  intro z
  obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective z
  exact DFunLike.congr_fun he x

variable [DecidableEq ι]

theorem coneMatrix_square (p : G.Cone →ₐ[K] S) : V.coneMatrix b p ^ 2 = 0 := by
  rw [coneMatrix,←genericTangent_square_eval,←genericTangent_square]
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,AlgHom.comp_apply,Matrix.zero_apply]
  have hz : G.polyD.restrict (G.polyD.d (V.genericTangent b i j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.subset_span ⟨_,rfl⟩))
  rw [hz,map_zero]

theorem coneMatrix_conjugate (s : G.Smooth) (p : G.Cone →ₐ[K] S) (g : G.Point S) :
    V.coneMatrix b ((G.coneAction s).point p g) =
      (V.pointMatrix b S g)⁻¹ * V.coneMatrix b p * V.pointMatrix b S g := by
  rw [coneMatrix,cone_point,matrixOf_conjugate,coneMatrix]

namespace FaithfulOnTests
variable {V} (h : V.FaithfulOnTests) [IsReduced S]
include h

theorem cone_image (m : Matrix ι ι S) :
    (∃ p : G.Cone →ₐ[K] S, V.coneMatrix b p = m) ↔ m ∈ V.tangentImage b S ∧ m ^ 2 = 0 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨V.coneMatrix_mem b p,V.coneMatrix_square b p⟩
  rintro ⟨hm,hs⟩
  obtain ⟨v,hv,rfl⟩ := (V.mem_tangentImage b m).mp hm
  obtain ⟨p,hp⟩ := (G.conePoints (R := S)).surjective
    ⟨v,hv,(h.square_zero_iff b hv).mpr hs⟩
  exact ⟨p,congrArg (V.matrixOf b) (congrArg Subtype.val hp)⟩

/-- The pointwise comparison with the ordinary matrix square-zero locus. -/
def matrixConeEquiv :
    (G.Cone →ₐ[K] S) ≃ {m : Matrix ι ι S // m ∈ V.tangentImage b S ∧ m ^ 2 = 0} :=
  Equiv.ofBijective (fun p => ⟨V.coneMatrix b p,V.coneMatrix_mem b p,V.coneMatrix_square b p⟩)
    ⟨fun _ _ e => h.cone_injective b (congrArg Subtype.val e),fun m => by
      obtain ⟨p,hp⟩ := (h.cone_image b m.val).mpr m.property
      exact ⟨p,Subtype.ext hp⟩⟩

theorem matrixConeEquiv_val (p : G.Cone →ₐ[K] S) :
    (h.matrixConeEquiv b p).val = V.coneMatrix b p := rfl

theorem matrixConeEquiv_natural [IsReduced T] (f : S →ₐ[K] T) (p : G.Cone →ₐ[K] S) :
    (h.matrixConeEquiv b (f.comp p)).val = (h.matrixConeEquiv b p).val.map f := rfl

theorem matrixConeEquiv_conjugate (s : G.Smooth) (p : G.Cone →ₐ[K] S) (g : G.Point S) :
    (h.matrixConeEquiv b ((G.coneAction s).point p g)).val =
      (V.pointMatrix b S g)⁻¹ * (h.matrixConeEquiv b p).val * V.pointMatrix b S g :=
  V.coneMatrix_conjugate b s p g

end FaithfulOnTests
end
end CharTwo.AffineGroup.Representation
