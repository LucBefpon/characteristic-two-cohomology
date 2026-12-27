import PhaseTwo.SpectrumPoints
import PhaseTwo.COrderRestriction
import PhaseTwo.Multiplicity
import CharTwo.VertexCharacters
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The graph of the marked correspondence inside the ambient spectra

On arbitrary primes the descended map agrees with the ambient homeomorphism.
On closed primes we recover exactly the release's two equations for the marks.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def primeOf (c : R →ₐ[K] K) : PrimeSpectrum R := ⟨RingHom.ker c, RingHom.ker_isPrime c⟩

theorem primeOf_closed (c : R →ₐ[K] K) :
    IsClosed ({primeOf c} : Set (PrimeSpectrum R)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective c (point_surj c))

theorem primeOf_injective : Function.Injective (primeOf (R := R) (K := K)) := by
  intro c l he
  apply AlgHom.ext
  intro a
  have h : a - algebraMap K R (c a) ∈ (primeOf c).asIdeal := by
    change c _ = 0
    rw [map_sub, c.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at h
  change l (a - algebraMap K R (c a)) = 0 at h
  rw [map_sub, l.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h
  exact h.symm

/-- Closed refers to the topology on PrimeSpectrum. -/
theorem closed_iff_mark (K : Type) [Field K] [Algebra K R] [IsAlgClosed K]
    [Algebra.FiniteType K R] (P : PrimeSpectrum R) :
    IsClosed ({P} : Set (PrimeSpectrum R)) ↔ ∃! c : R →ₐ[K] K, primeOf c = P := by
  constructor
  · intro h
    have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mp h
    obtain ⟨c, hc⟩ := CharTwo.Vertex.maximal_character K P.asIdeal
    have e : primeOf c = P := PrimeSpectrum.ext hc
    exact ⟨c, e, fun l hl => primeOf_injective (hl.trans e.symm)⟩
  · rintro ⟨c, rfl, _⟩
    exact primeOf_closed c

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A}
    {red : G.Reductive} {x : Null G}

def groupInvariantSpec (red : G.Reductive) (x : Null G) :
    PrimeSpectrum (GroupCoord red x) ≃ₜ PrimeSpectrum (groupRing red x) :=
  purelyInseparableHomeomorph (groupRing red x).val.toRingHom
    (two_eq_zero_of_algebra (K := K) _) Subtype.val_injective
    (PhaseTwo.Residual.groupRing_squares red x)

def lieInvariantSpec (red : G.Reductive) (x : Null G) :
    PrimeSpectrum (Coord x.property) ≃ₜ PrimeSpectrum (lieRing red x) :=
  purelyInseparableHomeomorph (lieRing red x).val.toRingHom
    (two_eq_zero_of_algebra (K := K) _) Subtype.val_injective
    (fun a => ⟨⟨a ^ 2, (lieAct red x).squares_le (sq_mem K a)⟩, rfl⟩)

/-- The restrictions to the two invariant algebras, with the descended isomorphism in between. -/
def pairSpec (e : lieRing red x ≃ₐ[K] groupRing red x) :
    PrimeSpectrum (GroupCoord red x) ≃ₜ PrimeSpectrum (Coord x.property) :=
  ((groupInvariantSpec red x).trans (ringEquivHomeomorph e.toRingEquiv)).trans
    (lieInvariantSpec red x).symm

variable {e : lieRing red x ≃ₐ[K] groupRing red x}

theorem pairSpec_restrict (e : lieRing red x ≃ₐ[K] groupRing red x)
    (P : PrimeSpectrum (GroupCoord red x)) :
    PrimeSpectrum.comap (lieRing red x).val.toRingHom (pairSpec e P) =
      PrimeSpectrum.comap e.toRingHom
        (PrimeSpectrum.comap (groupRing red x).val.toRingHom P) := by
  change lieInvariantSpec red x _ = _
  rw [pairSpec, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

/-- This square compares the actual embeddings of both closures at every prime. -/
theorem pairSpec_ambient (he : RestrictedSplitting red x e)
    (P : PrimeSpectrum (GroupCoord red x)) :
    psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom (pairSpec e P) := by
  apply (coneSpecEquivExt red).injective
  rw [psiSpec, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  ext a
  change groupRes red x (G.evalT (PhaseTwo.splitting red a)) ∈ P.asIdeal ↔
    quotient x.property (evalExt red a) ∈ (pairSpec e P).asIdeal
  rw [← fromExt_val]
  have h := congrArg PrimeSpectrum.asIdeal (pairSpec_restrict e P)
  have h' := SetLike.ext_iff.mp h (fromExt red x a)
  change (fromExt red x a).val ∈ (pairSpec e P).asIdeal ↔
    (e (fromExt red x a)).val ∈ P.asIdeal at h'
  rw [he.ext_square] at h'
  exact h'.symm

theorem pairSpec_mark (e : lieRing red x ≃ₐ[K] groupRing red x)
    (c : GroupCoord red x →ₐ[K] K) :
    pairSpec e (primeOf c) = primeOf (pairOf e c) := by
  apply (lieInvariantSpec red x).injective
  rw [pairSpec, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact congrArg primeOf (pairOf_marks e c).symm

theorem ambient_iff_pairSpec (he : RestrictedSplitting red x e)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property)) :
    psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q ↔ pairSpec e P = Q := by
  rw [pairSpec_ambient he]
  exact (PrimeSpectrum.comap_injective_of_surjective _ (quotient_surjective x.property)).eq_iff

theorem ambient_iff_marks (red : G.Reductive) (x : Null G)
    (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) :
    psiSpec red (PhaseTwo.splitting red)
        (PrimeSpectrum.comap (groupRes red x).toRingHom (primeOf c)) =
      PrimeSpectrum.comap (quotient x.property).toRingHom (primeOf l) ↔
    ∃ x₀ : Null G, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val := by
  obtain ⟨e, he, _⟩ := unique_restriction red x
  rw [ambient_iff_pairSpec he, pairSpec_mark, primeOf_injective.eq_iff, pairOf_iff he]

/-- Only the group prime needs a closedness hypothesis. -/
theorem recover_marks (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q) :
    ∃ (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) (x₀ : Null G),
      primeOf c = P ∧ primeOf l = Q ∧
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val := by
  let := group_finite red x
  obtain ⟨c, rfl, _⟩ := (closed_iff_mark K P).mp hc
  obtain ⟨e, he, _⟩ := unique_restriction red x
  rw [ambient_iff_pairSpec he, pairSpec_mark] at hp
  obtain ⟨x₀, h₀, hl⟩ := (pairOf_iff he (c := c)).mp rfl
  exact ⟨c, pairOf e c, x₀, rfl, hp, h₀, hl⟩

end
end SchemeMarked

#print axioms SchemeMarked.closed_iff_mark
#print axioms SchemeMarked.pairSpec_ambient
#print axioms SchemeMarked.pairSpec_mark
#print axioms SchemeMarked.ambient_iff_marks
#print axioms SchemeMarked.recover_marks
