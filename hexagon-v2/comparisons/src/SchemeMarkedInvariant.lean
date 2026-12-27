import SchemeMarkedSpectrum

/-!
# The actual restriction diagram on invariant primes

The ambient pairing on invariant spectra is induced by an algebra
isomorphism. Hence this diagram gives isomorphisms on all local rings.
For ordinary closures only a homeomorphism was used.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

theorem localization_over_equiv (e : R ≃ₐ[K] S)
    (P : PrimeSpectrum S) (Q : PrimeSpectrum R) (he : PrimeSpectrum.comap e.toRingHom P = Q) :
    ∃! E : Localization.AtPrime Q.asIdeal ≃ₐ[K] Localization.AtPrime P.asIdeal,
      ∀ a : R, E (algebraMap R _ a) = algebraMap S _ (e a) := by
  have hm : Q.asIdeal.primeCompl.map e = P.asIdeal.primeCompl := by
    subst Q
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hb
      obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, hb, rfl⟩
  let E := IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime Q.asIdeal) (Localization.AtPrime P.asIdeal) e hm
  have hE (a : R) : E (algebraMap R _ a) = algebraMap S _ (e a) :=
    IsLocalization.algEquivOfAlgEquiv_eq hm a
  refine ⟨E, hE, ?_⟩
  intro F hF
  have h : F.toRingHom = E.toRingHom := by
    apply IsLocalization.ringHom_ext Q.asIdeal.primeCompl
    exact RingHom.ext fun a => (hF a).trans (hE a).symm
  exact AlgEquiv.ext fun a => DFunLike.congr_fun h a

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A}
    {red : G.Reductive} {x : Null G} {e : lieRing red x ≃ₐ[K] groupRing red x}

/-- Compute the graph using the maps from the original two ambient rings. -/
theorem invariant_ambient_iff (he : RestrictedSplitting red x e)
    (P : PrimeSpectrum (groupRing red x)) (Q : PrimeSpectrum (lieRing red x)) :
    PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom Q ↔ PrimeSpectrum.comap e.toRingHom P = Q := by
  have h : PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom (PrimeSpectrum.comap e.toRingHom P) := by
    ext a
    change fromTate red x (PhaseTwo.splitting red a) ∈ P.asIdeal ↔
      e (fromExt red x a) ∈ P.asIdeal
    rw [he.ext_square]
  rw [h]
  exact (PrimeSpectrum.comap_injective_of_surjective _ (fromExt_surj red x)).eq_iff

/-- Arbitrary primes, with no closedness assumption. The isomorphism is
characterized by its values on restrictions of ambient functions. -/
theorem theoremC_invariant_stalks (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (groupRing red x)) (Q : PrimeSpectrum (lieRing red x))
    (hp : PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom Q) :
    ∃! E : Localization.AtPrime Q.asIdeal ≃ₐ[K] Localization.AtPrime P.asIdeal,
      ∀ a : G.FirstExt, E (algebraMap (lieRing red x) _ (fromExt red x a)) =
        algebraMap (groupRing red x) _ (fromTate red x (PhaseTwo.splitting red a)) := by
  obtain ⟨e, he, _⟩ := unique_restriction red x
  obtain ⟨E, hE, hu⟩ := localization_over_equiv e P Q ((invariant_ambient_iff he P Q).mp hp)
  refine ⟨E, fun a => ?_, ?_⟩
  · rw [hE, he.ext_square]
  · intro F hF
    apply hu
    intro b
    obtain ⟨a, rfl⟩ := fromExt_surj red x b
    rw [he.ext_square]
    exact hF a

theorem pairOf_vertex (he : RestrictedSplitting red x e) :
    pairOf e (groupOne red x) = lieOrigin red x := by
  apply (pairOf_iff he).mpr
  refine ⟨⟨0, G.local_rsq_zero⟩, ?_, ?_⟩
  · rw [expPoint_zero]
    exact AlgHom.ext fun a => groupOne_apply red x a
  · exact AlgHom.ext fun p => lieOrigin_apply red x p

theorem invariant_vertex_iff (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (groupRing red x)) (Q : PrimeSpectrum (lieRing red x))
    (hp : PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom Q) :
    P = primeOf (groupMark (groupOne red x)) ↔
      Q = primeOf (lieMark red (x := x) (lieOrigin red x)) := by
  obtain ⟨e, he, _⟩ := unique_restriction red x
  have hv : PrimeSpectrum.comap e.toRingHom (primeOf (groupMark (groupOne red x))) =
      primeOf (lieMark red (x := x) (lieOrigin red x)) := by
    rw [← pairOf_vertex he, pairOf_marks]
    rfl
  rw [← (invariant_ambient_iff he P Q).mp hp, ← hv]
  exact (ringEquivHomeomorph e.toRingEquiv).injective.eq_iff.symm

/-- Lift a pair of invariant primes to the unique ordinary marks above
them. A closedness test on the first invariant prime is enough. -/
theorem recover_invariant_marks (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (groupRing red x)) (Q : PrimeSpectrum (lieRing red x))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (groupRing red x))))
    (hp : PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom Q) :
    ∃ (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) (x₀ : Null G),
      primeOf (groupMark c) = P ∧ primeOf (lieMark red (x := x) l) = Q ∧
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val ∧
      (∀ c', primeOf (groupMark c') = P → c' = c) ∧
      (∀ l', primeOf (lieMark red (x := x) l') = Q → l' = l) := by
  obtain ⟨e, he, _⟩ := unique_restriction red x
  let := group_finite red x
  have h₁ := (groupInvariantSpec red x).symm.isClosedMap _ hc
  rw [Set.image_singleton] at h₁
  obtain ⟨c, hc', _⟩ := (closed_iff_mark K _).mp h₁
  have hP : primeOf (groupMark c) = P :=
    (congrArg (groupInvariantSpec red x) hc').trans ((groupInvariantSpec red x).apply_symm_apply P)
  have hQ : primeOf (lieMark red (x := x) (pairOf e c)) = Q := by
    rw [pairOf_marks]
    change PrimeSpectrum.comap e.toRingHom (primeOf (groupMark c)) = Q
    rw [hP]
    exact (invariant_ambient_iff he P Q).mp hp
  obtain ⟨x₀, h₀, hl⟩ := (pairOf_iff (c := c) he).mp rfl
  exact ⟨c, pairOf e c, x₀, hP, hQ, h₀, hl,
    fun _ h => (group_marks red x).1 (primeOf_injective (h.trans hP.symm)),
    fun _ h => (lie_marks red x).1 (primeOf_injective (h.trans hQ.symm))⟩

end
end SchemeMarked

#print axioms SchemeMarked.localization_over_equiv
#print axioms SchemeMarked.invariant_ambient_iff
#print axioms SchemeMarked.theoremC_invariant_stalks
#print axioms SchemeMarked.pairOf_vertex
#print axioms SchemeMarked.invariant_vertex_iff
#print axioms SchemeMarked.recover_invariant_marks
