import CharTwo.VertexMatrixConePoints

/-!
# Matrix coordinates generate the symmetric algebra

For a faithful representation, the entries of the universal tangent
matrix span all linear coordinates. Indeed a functional annihilating
them gives a tangent vector with zero matrix. This also gives
homogeneous lifts in every degree, over arbitrary fields.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A M S T ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A}

abbrev MatPoly (ι K : Type) [Field K] := MvPolynomial (ι × ι) K

def variableMatrix (ι K : Type) [Field K] : Matrix ι ι (MatPoly ι K) :=
  Matrix.of fun i j => X (i,j)

def evalMatrix (m : Matrix ι ι S) : MatPoly ι K →ₐ[K] S := aeval fun k => m k.1 k.2

theorem evalMatrix_X (m : Matrix ι ι S) (i j : ι) :
    evalMatrix (K := K) m (X (i,j)) = m i j := aeval_X _ _

theorem evalMatrix_comp (f : S →ₐ[K] T) (m : Matrix ι ι S) :
    f.comp (evalMatrix m) = evalMatrix (m.map f) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [AlgHom.comp_apply,evalMatrix_X,evalMatrix_X,Matrix.map_apply]

theorem evalMatrix_unique (f : MatPoly ι K →ₐ[K] S) :
    f = evalMatrix ((variableMatrix ι K).map f) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [evalMatrix_X]
  rfl

theorem variableMatrix_eval (m : Matrix ι ι S) :
    (variableMatrix ι K).map (evalMatrix m) = m :=
  Matrix.ext fun i j => evalMatrix_X m i j

variable [CharP K 2] [Algebra.FiniteType K A]
    (V : G.Representation M) (b : Module.Basis ι K M)

def tangentRestriction : MatPoly ι K →ₐ[K] G.Q :=
  evalMatrix (V.genericTangent b)

theorem tangentRestriction_X (i j : ι) :
    V.tangentRestriction b (X (i,j)) = G.linearJet (V.entry b i j) := evalMatrix_X _ _ _

theorem tangentRestriction_homogeneous {n : ℕ} {p : MatPoly ι K} (hp : p.IsHomogeneous n) :
    (V.tangentRestriction b p).IsHomogeneous n :=
  Local.map_homogeneous _ (fun ⟨i,j⟩ => by
    rw [tangentRestriction_X]
    exact V.genericTangent_homogeneous b i j) hp

theorem tangentRestriction_comp (p : G.Q →ₐ[K] S) :
    p.comp (V.tangentRestriction b) = evalMatrix (V.matrixOf b (G.vector p)) :=
  evalMatrix_comp _ _

namespace FaithfulOnTests
variable [Fintype ι] {V} (h : V.FaithfulOnTests)
include h

theorem linear_lift (r : G.Index) :
    ∃ p : MatPoly ι K, p.IsHomogeneous 1 ∧ V.tangentRestriction b p = X r := by
  let L := (homogeneousSubmodule (ι × ι) K 1).map (V.tangentRestriction b).toLinearMap
  suffices X r ∈ L by
    obtain ⟨p,hp,he⟩ := this
    exact ⟨p,(mem_homogeneousSubmodule _ _).mp hp,he⟩
  by_contra hn
  obtain ⟨f,hr,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := L) hn inferInstance
  let v := f.comp G.linearJet
  have hv : DerivesAt (1 : G.Point K) v := by
    intro a d
    simp only [v,LinearMap.comp_apply,linearJet_product,map_add,map_smul,
      Point.one_eval,Algebra.algebraMap_self_apply,smul_eq_mul]
  have he : V.matrixOf b v = V.matrixOf b (0 : A →ₗ[K] K) := by
    apply Matrix.ext
    intro i j
    have hl : G.linearJet (V.entry b i j) ∈ L :=
      ⟨X (i,j),(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K _),
        V.tangentRestriction_X b i j⟩
    have hm : f (G.linearJet (V.entry b i j)) ∈ L.map f := ⟨_,hl,rfl⟩
    rw [hf,Submodule.mem_bot] at hm
    exact hm
  have hz := h.tangent_ext b hv (G.tangentVectors K).zero_mem he
  apply hr
  rw [←G.linearJet_coordLift]
  exact LinearMap.congr_fun hz (G.coordLift r)

theorem graded_section :
    ∃ s : G.Q →ₐ[K] MatPoly ι K, (V.tangentRestriction b).comp s = AlgHom.id K G.Q ∧
      ∀ (n : ℕ) (p : G.Q), p.IsHomogeneous n → (s p).IsHomogeneous n := by
  choose p hp he using h.linear_lift b
  refine ⟨aeval p,MvPolynomial.algHom_ext fun i => ?_,fun n q hq =>
    Local.map_homogeneous _ (fun i => by rw [aeval_X]; exact hp i) hq⟩
  rw [AlgHom.comp_apply,aeval_X,he,AlgHom.id_apply]

theorem tangent_surjective : Function.Surjective (V.tangentRestriction b) := by
  obtain ⟨s,hs,_⟩ := h.graded_section b
  exact fun p => ⟨s p, DFunLike.congr_fun hs p⟩

theorem tangent_degree (n : ℕ) :
    (homogeneousSubmodule (ι × ι) K n).map (V.tangentRestriction b).toLinearMap =
      homogeneousSubmodule G.Index K n := by
  obtain ⟨s,hs,hg⟩ := h.graded_section b
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (mem_homogeneousSubmodule _ _).mpr
      (V.tangentRestriction_homogeneous b ((mem_homogeneousSubmodule _ _).mp hp))
  exact fun p hp => ⟨s p,(mem_homogeneousSubmodule _ _).mpr
    (hg n p ((mem_homogeneousSubmodule _ _).mp hp)),DFunLike.congr_fun hs p⟩

theorem tangent_kernel (m : Matrix ι ι S) :
    RingHom.ker (V.tangentRestriction b).toRingHom ≤ RingHom.ker (evalMatrix (K := K) m).toRingHom ↔
      m ∈ V.tangentImage b S := by
  constructor
  · intro hk
    let p := (V.tangentRestriction b).liftOfSurjective (h.tangent_surjective b) (evalMatrix m) hk
    refine (V.mem_tangentImage b m).mpr ⟨_,G.vector_derives p,Matrix.ext fun i j => ?_⟩
    rw [matrixOf_apply,vector_apply,←tangentRestriction_X]
    exact (AlgHom.liftOfSurjective_apply _ _ _ hk _).trans (evalMatrix_X m i j)
  intro hm
  obtain ⟨v,hv,rfl⟩ := (V.mem_tangentImage b m).mp hm
  have he := V.tangentRestriction_comp b (G.ofVector v)
  rw [G.vector_ofVector hv] at he
  rw [←he]
  intro p hp
  change (G.ofVector v) (V.tangentRestriction b p) = 0
  rw [show V.tangentRestriction b p = 0 from hp,map_zero]

end FaithfulOnTests
end
end CharTwo.AffineGroup.Representation
