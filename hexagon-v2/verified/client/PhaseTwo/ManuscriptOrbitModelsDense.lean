import PhaseTwo.ManuscriptOrbitModelsConical
import PhaseTwo.ManuscriptOrbitFaces
import PhaseTwo.RepDMaps

/-!
# Passing between ambient loci and their dense orbit presentations

We simultaneously identify the dense Lie closure and its paired group
closure with their full ambient loci. Both isomorphisms commute with
the original embeddings in the Lie algebra and in the group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

theorem dense (red : G.Reductive) :
    ∃ a : Null G, Function.Bijective (groupRes red a) ∧
      Function.Bijective (quotient a.property) := by
  obtain ⟨_,_⟩ := paired_domains red
  obtain ⟨a,ha⟩ := cone_prime red (I := ⊥) Ideal.isPrime_bot (by
    intro _ x hx
    rw [Ideal.mem_bot] at hx
    rw [hx,map_zero,Ideal.mem_bot])
  obtain ⟨b,hb⟩ := group_prime red (I := ⊥) Ideal.isPrime_bot (by
    intro _ x hx
    rw [Ideal.mem_bot] at hx
    rw [hx,map_zero,Ideal.mem_bot])
  have h : groupIdeal red a = ⊥ := by
    apply bot_unique
    rw [← hb,← inclusion_iff,ha]
    exact bot_le
  refine ⟨a,⟨?_,(group_model red a).onto⟩,⟨?_,quotient_surjective a.property⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro b hb
    have hm : b ∈ groupIdeal red a := (groupRes_zero red a b).mp hb
    rwa [h,Ideal.mem_bot] at hm
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hm : b ∈ coneIdeal a := (quotient_zero a.property b).mp hb
  rwa [ha,Ideal.mem_bot] at hm

def atZero (G : AffineGroup K A) : G.Cone →ₐ[K] K :=
  coneEval 0 G.local_rsq_zero

theorem dense_iff (red : G.Reductive) :
    ∃ (a : Null G) (e : G.Involutions ≃ₐ[K] GroupCoord red a)
      (f : G.Cone ≃ₐ[K] Coord a.property),
      e.toAlgHom.comp (Inversion.restrict G.σ) = groupRestrict red a ∧
      f.toAlgHom.comp G.polyD.restrict = lieRestrict a ∧
      (groupOne red a).comp e.toAlgHom = atIdentity G ∧
      (lieOrigin red a).comp f.toAlgHom = atZero G := by
  obtain ⟨a,ha,hb⟩ := dense red
  refine ⟨a,AlgEquiv.ofBijective _ ha,AlgEquiv.ofBijective _ hb,rfl,rfl,?_,?_⟩
  · apply AlgHom.ext
    intro b
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ b
    exact groupOne_apply red a c
  apply AlgHom.ext
  intro b
  obtain ⟨c,rfl⟩ := G.polyD.restrict_surjective b
  exact (lieOrigin_apply red a c).trans (coneEval_poly _ G.local_rsq_zero c).symm

theorem conical (red : G.Reductive) (a : Null G) : Conical (lieOrigin red a) := by
  let := coord_domain red a
  let := (tangentMap red a).toRingHom.domain_nontrivial
  let : CharP (tangent red a) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  exact vertex_conical (tangentMap_surj red a) (Graded.of_squares (tangentMap_zero red a))
    (lie_ideal_eq red a)

theorem at_zero (red : G.Reductive) :
    Conical (atZero G) ∧ Compares K (RingHom.ker (atIdentity G)) (RingHom.ker (atZero G)) := by
  obtain ⟨a,e,f,_,_,he,hf⟩ := dense_iff red
  exact ⟨(conical red a).change f hf,
    ((Cone.paired_vertices red a).left (equivalent_equiv e he)).right (equivalent_equiv f hf).symm⟩

end PhaseTwo.ManuscriptOrbit.Models
