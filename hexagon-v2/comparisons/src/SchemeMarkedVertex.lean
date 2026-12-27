import SchemeMarkedDirections
import SchemeMarkedDifferentials
import SchemeMarkedInitial

/-!
# The embedded local cone at the identity

The polynomial coordinates of the cone are exactly the restrictions
of the Lie coordinates along the embedded tangent map. Its image on
reduced tests is the paired Lie closure, and its image on K-points is
the actual set in the Lie algebra, before taking its linear span.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees CharTwo.Symbol
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity
open IsLocalRing MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1050000

universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G)

def vertexLocalization :
    tangent red x ≃ₐ[K] Tangent (maximalIdeal (Stalk (groupOne red x))) :=
  (changeGr K (congrArg adic (group_ideal_eq red x).symm)).trans (coneAt _)

def vertexPolynomial :
    G.Q →ₐ[K] Tangent (maximalIdeal (Stalk (groupOne red x))) :=
  (vertexLocalization red x).toAlgHom.comp (initialMap G (groupIdeal red x))

theorem vertexPolynomial_surj : Function.Surjective (vertexPolynomial red x) :=
  (vertexLocalization red x).surjective.comp (initialMap_surj red.smooth (groupIdeal red x))

theorem vertexPolynomial_ker :
    RingHom.ker (vertexPolynomial red x) =
      Ideal.span {p : G.Q | ∃ (i : ℕ) (a : A) (ha : a ∈ G.m ^ i),
        a ∉ G.m ^ (i+1) ∧ groupRestrict red x a = 0 ∧ G.initial red.smooth a ha = p} := by
  rw [← vertex_initial_kernel]
  ext p
  change vertexLocalization red x (initialMap G (groupIdeal red x) p) = 0 ↔
    initialMap G (groupIdeal red x) p = 0
  exact map_eq_zero_iff _ (vertexLocalization red x).injective

/-- Compare each ambient differential, with no choice of tangent basis. -/
theorem vertexPolynomial_linear (a : A) :
    vertexPolynomial red x (G.linearJet a) =
      (cotangentPiece K (maximalIdeal (Stalk (groupOne red x)))
        (linearGerm (groupOne red x) (groupRestrict red x a))).val := by
  have ha : G.centered a ∈ G.m ^ 1 := by rw [pow_one]; exact G.centered_mem a
  have he : G.initial red.smooth (G.centered a) ha = G.linearJet a :=
    G.adicIso_linearSymbol red.smooth a
  rw [← he]
  change coneAt (groupOne red x) (changeGr K (congrArg adic (group_ideal_eq red x).symm)
      (initialMap G (groupIdeal red x) (G.initial red.smooth (G.centered a) ha))) =
    (cotangentPiece K _ (localCotangent (groupOne red x)
      (classAt (groupOne red x) (groupRestrict red x a)))).val
  rw [PhaseTwo.OrbitField.initial_term, changeGr_term, ← coneAt_class]
  apply congrArg (coneAt (groupOne red x))
  let b := center (groupOne red x) (groupRestrict red x a)
  change _ = (cotangentPiece K _ ((RingHom.ker (groupOne red x)).toCotangent b)).val
  rw [cotangentPiece_class]
  apply term_congr
  change groupRestrict red x (G.centered a) = (center (groupOne red x) (groupRestrict red x a)).val
  rw [G.centered_apply, center_val, map_sub, (groupRestrict red x).commutes, groupOne_apply]

theorem vertexPolynomial_square (p : G.Q) :
    lieRestrict x p = 0 ↔ vertexPolynomial red x (p ^ 2) = 0 := by
  change lieRestrict x p = 0 ↔ p ^ 2 ∈ RingHom.ker (vertexPolynomial red x)
  rw [vertexPolynomial_ker]
  exact vertex_initial_square red x p

theorem vertex_reduced_tests (D : Type u) [CommRing D] [Algebra K D] [IsReduced D] :
    Set.range (fun p : Tangent (maximalIdeal (Stalk (groupOne red x))) →ₐ[K] D =>
      p.comp (vertexPolynomial red x)) =
    Set.range (fun q : Coord x.property →ₐ[K] D => q.comp (lieRestrict x)) := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have hk : RingHom.ker (lieRestrict x) ≤ RingHom.ker (p.comp (vertexPolynomial red x)) := by
      intro r hr
      apply IsReduced.eq_zero
      exact ⟨2, by rw [← map_pow, AlgHom.comp_apply, (vertexPolynomial_square red x r).mp hr,
        map_zero]⟩
    exact ⟨_, AlgHom.liftOfSurjective_comp _ (lie_surj x) _ hk⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q.comp ((tangentMap red x).comp (vertexLocalization red x).symm.toAlgHom), ?_⟩
    apply AlgHom.ext
    intro r
    change q (tangentMap red x ((vertexLocalization red x).symm
      (vertexLocalization red x (initialMap G (groupIdeal red x) r)))) = q (lieRestrict x r)
    rw [AlgEquiv.symm_apply_apply, embedded]
    rfl

theorem vertex_evaluation (p : Tangent (maximalIdeal (Stalk (groupOne red x))) →ₐ[K] K) :
    p.comp (vertexPolynomial red x) =
      G.model.atVector (groupAtOne red x (direction p)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [← G.linearJet_coordLift i, AlgHom.comp_apply, vertexPolynomial_linear,
    G.linearJet_apply, G.model.atVector_linear, G.jetCovector_apply, groupAtOne_apply]
  rfl

/-- The image of the actual cone in the common ambient tangent space is
the Lie closure itself. Spanning it gives the common tangent space of C. -/
theorem theoremC_vertex_directions :
    Set.range (fun p : Tangent (maximalIdeal (Stalk (groupOne red x))) →ₐ[K] K =>
      groupAtOne red x (direction p)) = PhaseTwo.Span.closure x := by
  ext v
  rw [PhaseTwo.Span.mem_closure]
  change _ ↔ G.model.atVector v ∈
    Set.range (fun q : Coord x.property →ₐ[K] K => q.comp (lieRestrict x))
  rw [← vertex_reduced_tests red x K]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, vertex_evaluation red x p⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have he := (vertex_evaluation red x p).symm.trans hp
    apply G.model.basis.repr.injective
    apply Finsupp.ext
    intro i
    rw [← G.model.atVector_X, ← G.model.atVector_X, he]

end
end SchemeMarked

#print axioms SchemeMarked.vertexPolynomial_surj
#print axioms SchemeMarked.vertexPolynomial_ker
#print axioms SchemeMarked.vertexPolynomial_linear
#print axioms SchemeMarked.vertexPolynomial_square
#print axioms SchemeMarked.vertex_reduced_tests
#print axioms SchemeMarked.vertex_evaluation
#print axioms SchemeMarked.theoremC_vertex_directions
