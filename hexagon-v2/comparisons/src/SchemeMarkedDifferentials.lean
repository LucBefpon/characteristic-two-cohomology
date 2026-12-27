import SchemeMarkedLocal
import PhaseTwo.SpanAll
import PhaseTwo.CReviewStabilizer

/-!
# Local cotangent maps for Theorem C

These are the actual maps for the two orbit morphisms, and the embeddings
of the tangent spaces at the identity and zero in the same Lie algebra.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.OrbitRank CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Manuscript.Local
open IsLocalRing Module
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

abbrev TangentAt (x : R →ₐ[K] K) := Module.Dual K (CotangentSpace (Stalk x))

/-- The centered class of a function on the local ring. -/
def linearGerm (x : R →ₐ[K] K) : R →ₗ[K] CotangentSpace (Stalk x) :=
  (localCotangent x).toLinearMap.comp (classAt x)

theorem linearGerm_eval (x : R →ₐ[K] K) (v : TangentAt x) (a : R) :
    ((localDual x).symm v).val a = v (linearGerm x a) := rfl

/-- Pullback of local cotangent classes along the actual map on stalks. -/
def cotangentPull (f : R →ₐ[K] S) (y : S →ₐ[K] K) :
    CotangentSpace (Stalk (y.comp f)) →ₗ[K] CotangentSpace (Stalk y) :=
  Ideal.mapCotangent _ _ (Germ.germMap f (q := y) rfl) (map_le f y)

theorem cotangentPull_linearGerm (f : R →ₐ[K] S) (y : S →ₐ[K] K) (a : R) :
    cotangentPull f y (linearGerm (y.comp f) a) = linearGerm y (f a) := by
  change Ideal.mapCotangent _ _ _ _
    (localCotangent (y.comp f) ((RingHom.ker (y.comp f)).toCotangent (center _ a))) =
      localCotangent y ((RingHom.ker y).toCotangent (center _ (f a)))
  rw [localCotangent_class, localCotangent_class, Ideal.mapCotangent_toCotangent]
  apply congrArg (maximalIdeal (Stalk y)).toCotangent
  apply Subtype.ext
  change Germ.germMap f (q := y) rfl (Germ.η (y.comp f) (center (y.comp f) a).val) =
    Germ.η y (center y (f a)).val
  rw [Germ.germMap_base, center_val, center_val, map_sub f, f.commutes, AlgHom.comp_apply]

theorem cotangentPull_rank (f : R →ₐ[K] S) (y : S →ₐ[K] K) :
    finrank K (cotangentPull f y).range = finrank K (differential f y).range := by
  have h : (cotangentPull f y).dualMap.comp (localDual y).toLinearMap =
      (localDual (y.comp f)).toLinearMap.comp (differential f y) :=
    LinearMap.ext fun v => (differential_natural f y v).symm
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range,
      ← LinearMap.range_comp_of_range_eq_top _ (localDual y).range, h,
      LinearMap.range_comp, LinearEquiv.finrank_map_eq]

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A}

/-- Equal ranks of the pullbacks on m/m² for both actual orbit maps at any
two arguments. Neither orbit map is assumed to be separable. -/
theorem theoremC_orbit_pullbacks (red : G.Reductive) (x : Null G) (g g' : G.Point K) :
    finrank K (cotangentPull ((groupAction red x).orbitAt (groupPoint red x)) g.eval).range =
    finrank K (cotangentPull ((lieAct red x).orbitAt (atRep x.property)) g'.eval).range := by
  rw [cotangentPull_rank, cotangentPull_rank]
  exact PhaseTwo.CReview.differential_ranks red x (expPoint red x).property
    (IsConj.refl _) (group_model red x) g g'

def groupAtOne (red : G.Reductive) (x : Null G) :
    TangentAt (groupOne red x) →ₗ[K] G.lie :=
  (groupDifferential red x).comp (localDual (groupOne red x)).symm.toLinearMap

def lieAtZero (red : G.Reductive) (x : Null G) :
    TangentAt (lieOrigin red x) →ₗ[K] G.lie :=
  (lieDifferential red x).comp (localDual (lieOrigin red x)).symm.toLinearMap

theorem groupAtOne_apply (red : G.Reductive) (x : Null G)
    (v : TangentAt (groupOne red x)) (a : A) :
    (groupAtOne red x v).val.lin a = v (linearGerm (groupOne red x) (groupRestrict red x a)) :=
  linearGerm_eval _ v _

theorem lieAtZero_apply (red : G.Reductive) (x : Null G)
    (v : TangentAt (lieOrigin red x)) (f : Module.Dual K G.lie) :
    f (lieAtZero red x v) = v (linearGerm (lieOrigin red x) (lieRestrict x (G.model.linear f))) :=
  (lieDifferential_apply red x ((localDual _).symm v) f).trans (linearGerm_eval _ v _)

theorem theoremC_vertex (red : G.Reductive) (x : Null G) :
    Function.Injective (groupAtOne red x) ∧ Function.Injective (lieAtZero red x) ∧
    (groupAtOne red x).range = Submodule.span K (PhaseTwo.Span.closure x) ∧
    (lieAtZero red x).range = Submodule.span K (PhaseTwo.Span.closure x) := by
  have h := PhaseTwo.Span.vertex red x
  refine ⟨h.group_inj.comp (localDual _).symm.injective,
    h.lie_inj.comp (localDual _).symm.injective, ?_, ?_⟩
  · rw [groupAtOne, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact h.group_range
  · rw [lieAtZero, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact h.lie_range

/-- Equality as embedded subspaces determines a unique identification. -/
theorem vertex_identification (red : G.Reductive) (x : Null G) :
    ∃! e : TangentAt (groupOne red x) ≃ₗ[K] TangentAt (lieOrigin red x),
      ∀ v, lieAtZero red x (e v) = groupAtOne red x v := by
  obtain ⟨hi, hj, hr, hs⟩ := theoremC_vertex red x
  let i := LinearEquiv.ofInjective _ hi
  let j := LinearEquiv.ofInjective _ hj
  let u := i.trans (LinearEquiv.ofEq _ _ (hr.trans hs.symm))
  have he (v) : lieAtZero red x ((u.trans j.symm) v) = groupAtOne red x v :=
    congrArg Subtype.val (j.apply_symm_apply (u v))
  exact ⟨u.trans j.symm, he, fun e h => LinearEquiv.ext fun v => hj ((h v).trans (he v).symm)⟩

end
end SchemeMarked

#print axioms SchemeMarked.cotangentPull_linearGerm
#print axioms SchemeMarked.cotangentPull_rank
#print axioms SchemeMarked.theoremC_orbit_pullbacks
#print axioms SchemeMarked.groupAtOne_apply
#print axioms SchemeMarked.lieAtZero_apply
#print axioms SchemeMarked.theoremC_vertex
#print axioms SchemeMarked.vertex_identification
