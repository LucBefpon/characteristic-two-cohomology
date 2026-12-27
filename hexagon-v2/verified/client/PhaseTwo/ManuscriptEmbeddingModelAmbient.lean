import PhaseTwo.ManuscriptEmbeddingModelAffine

/-!
# Restriction of ambient projective coordinates on a standard chart
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {q : T →ₐ[K] S}
    {W : Type} [CommRing W] [Algebra K W] {V : G.AlgebraAction W}

/-- On an ambient standard open, the dehomogenized coefficients of the
homogeneous coordinates transform with their degrees and exhaust the
affine coordinate ring after multiplication by the nonzero section. -/
def Ambient (X : G.AlgebraAction R) (T : Subalgebra K E) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (_ : Algebra.FiniteType K W)
    (V : G.AlgebraAction W) (tr : Trivialization X V T) (l : W →ₐ[K] Polynomial T),
    (∀ w i, tr.f i w = (l w).coeff i) ∧ ∀ z : T, ∃ N : ℕ, ∀ m ≥ N, ∃ w : W,
      l w = Polynomial.C z * Polynomial.X ^ m

theorem Ambient.restrict [IsDomain R] [CharP R 2] [IsDomain S] (sep : G.separating)
    (h : Ambient X T) (hq : Function.Surjective q)
    (hp : InvariantPoint X (RingHom.ker q)) : Coordinates X q := by
  obtain ⟨W,_,_,_,V,tr,l,hf,hl⟩ := h
  let f := (Polynomial.mapAlgHom q).comp l
  have he (w : W) (i : ℕ) : q (tr.f i w) = (f w).coeff i := by
    rw [hf,AlgHom.comp_apply,Polynomial.coe_mapAlgHom,Polynomial.coeff_map]
    rfl
  obtain ⟨Z,hZ⟩ := action_on_cone sep tr hp f he
  let := Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective
  refine ⟨W,_,_,f.range,_,_,inferInstance,inferInstance,V,Z,_,hZ,f.rangeRestrict_surjective,tr,f.range.val,
    ⟨Subtype.val_injective,?_⟩,he⟩
  intro z
  obtain ⟨z,rfl⟩ := hq z
  obtain ⟨N,hN⟩ := hl z
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨w,hw⟩ := hN m hm
  refine ⟨f.rangeRestrict w,?_⟩
  change f w = _
  rw [AlgHom.comp_apply,hw,map_mul,map_pow,Polynomial.coe_mapAlgHom,Polynomial.map_C,
    Polynomial.map_X]
  rfl

end
end PhaseTwo.ManuscriptEmbedding.Model
