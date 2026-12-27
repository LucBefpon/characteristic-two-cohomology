import PhaseTwo.ConeChange

/-!
# The graded scheme comparison at the two vertices
-/
namespace PhaseTwo.Cone
noncomputable section
open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

open CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.Orbit

theorem at_vertex [IsReduced B] {g : Tangent m →ₐ[K] B}
    (hs : Function.Surjective g) (hg : Graded (RingHom.ker g))
    (hz : ∀ a, g a = 0 ↔ a^2 = 0) :
    Compares K m (vertex g) := by
  let e := vertexTangent hs hg
  refine ⟨e.symm.toAlgHom.comp g,?_,e.symm.surjective.comp hs,
    isReduced_of_injective e e.injective,?_⟩
  · intro q a ha
    have hm : g a ∈ adic (vertex g) q := (vertex_power hs q _).mpr
      ⟨a,Above.of_piece ha le_rfl,rfl⟩
    refine mem_piece.mpr ⟨_,hm,?_⟩
    change term _ q _ hm = e.symm (g a)
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    unfold e vertexTangent
    rw [AlgEquiv.trans_apply,changeGr_term,NatGrading.grEquiv_term]
    change (vertexGrading hs hg).proj q (g a) = g a
    rw [vertex_projection hs hg,project_eq ha]
  intro a ha
  exact (hz a).mp (e.symm.injective (ha.trans (map_zero e.symm).symm))

open CharTwo.AffineGroup CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R] {G : AffineGroup K R}

theorem paired_vertices (red : G.Reductive) (a : Null G) :
    Compares K (RingHom.ker (Span.groupOne red a)) (RingHom.ker (Span.lieOrigin red a)) := by
  let := coord_domain red a
  let := (tangentMap red a).toRingHom.domain_nontrivial
  let : CharP (tangent red a) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  rw [group_ideal_eq,lie_ideal_eq]
  exact at_vertex (tangentMap_surj red a) (Graded.of_squares (tangentMap_zero red a))
    (tangentMap_zero red a)

end
end PhaseTwo.Cone
