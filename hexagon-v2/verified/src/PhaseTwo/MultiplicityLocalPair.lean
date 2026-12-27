import PhaseTwo.Multiplicity
import PhaseTwo.MultiplicityLocalCone
import PhaseTwo.MultiplicityLocalProduct
import PhaseTwo.SpanVertex

/-!
# Local comparison from a pair of residual vertices

The reduction and the Hilbert–Samuel comparison at the vertices
are unconditional. The tangent dimension is obtained from the same
linear span. The conclusion then holds after arbitrary étale local
products with affine spaces of the same dimension on both sides.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open CharTwo.AffineGroup.OrbitRank
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem group_ideal_eq (red : G.Reductive) (x : Null G) :
    RingHom.ker (Span.groupOne red x) = groupVertex red x := by
  obtain ⟨u,hu,hk⟩ := group_origin red x
  have he : Span.groupOne red x = u := by
    apply AlgHom.ext
    intro a
    obtain ⟨r,rfl⟩ := Span.group_surj red x a
    exact (Span.groupOne_apply red x r).trans (DFunLike.congr_fun hu r).symm
  rw [he,hk]

theorem lie_ideal_eq (red : G.Reductive) (x : Null G) :
    RingHom.ker (Span.lieOrigin red x) = lieVertex red x := by
  obtain ⟨v,hv,hk⟩ := lie_origin red x
  have he : Span.lieOrigin red x = v := by
    apply AlgHom.ext
    intro a
    obtain ⟨r,rfl⟩ := Span.lie_surj x a
    exact (Span.lieOrigin_apply red x r).trans
      (DFunLike.congr_fun hv (G.polyD.restrict r)).symm
  rw [he,hk]

def lieTangentEquiv (red : G.Reductive) (x : Null G) :
    Tangent (lieVertex red x) ≃ₐ[K] Coord x.property := by
  let := coord_domain red x
  let := (tangentMap red x).toRingHom.domain_nontrivial
  let : CharP (tangent red x) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  exact vertexTangent (tangentMap_surj red x) (Graded.of_squares (tangentMap_zero red x))

def reducedCongr {R : Type} [CommRing R] [Algebra K R] {I J : Ideal R} (h : I = J) :
    Reduced (Tangent I) ≃ₐ[K] Reduced (Tangent J) := by
  subst J
  exact AlgEquiv.refl

theorem reduced_vertices (red : G.Reductive) (x : Null G) :
    Nonempty (reducedAt (Span.groupOne red x) ≃ₐ[K] reducedAt (Span.lieOrigin red x)) := by
  let := coord_domain red x
  let := (tangentMap red x).toRingHom.domain_nontrivial
  let : CharP (tangent red x) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  let e := reducedVertexTangent (tangentMap_surj red x) (Graded.of_squares (tangentMap_zero red x))
  exact ⟨(reducedCongr (group_ideal_eq red x)).trans
    (((reducedTangent red x).trans e.symm).trans (reducedCongr (lie_ideal_eq red x).symm))⟩

theorem paired_vertices (red : G.Reductive) (x : Null G) (h : Span.Vertex red x) :
    EqualAt (Span.groupOne red x) (Span.lieOrigin red x) := by
  obtain ⟨e⟩ := Span.Vertex.equiv red x h
  exact ⟨reduced_vertices red x,e.finrank_eq,by
    rw [group_ideal_eq,lie_ideal_eq,paired_multiplicity]⟩

theorem paired_products {S T : Type} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
    {u : S →ₐ[K] K} {v : T →ₐ[K] K} {n : ℕ}
    (red : G.Reductive) (x : Null G) (h : Span.Vertex red x)
    (hu : LocalIso u (origin (Span.groupOne red x) n))
    (hv : LocalIso v (origin (Span.lieOrigin red x) n)) : EqualAt u v := by
  let := group_finite red x
  let := lie_finite red x
  exact local_products hu hv (paired_vertices red x h)

end
end PhaseTwo.Multiplicity
