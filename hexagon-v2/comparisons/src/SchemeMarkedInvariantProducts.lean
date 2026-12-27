import SchemeMarkedInvariant
import SchemeMarkedResidual

/-! # Starting the product comparison on the invariant spectra themselves -/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- One closed invariant prime, equality in the two ambient invariant
spectra after splitting, and the exclusion of the vertex suffice. -/
theorem theoremC_invariant_products (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (groupRing red x)) (Q : PrimeSpectrum (lieRing red x))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (groupRing red x))))
    (hp : PrimeSpectrum.comap (PhaseTwo.splitting red).toRingHom
        (PrimeSpectrum.comap (fromTate red x).toRingHom P) =
      PrimeSpectrum.comap (fromExt red x).toRingHom Q)
    (hv : P ≠ primeOf (groupMark (groupOne red x))) :
    IsClosed ({Q} : Set (PrimeSpectrum (lieRing red x))) ∧
    Q ≠ primeOf (lieMark red (x := x) (lieOrigin red x)) ∧
    ∃ (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) (x₀ : Null G),
      primeOf (groupMark c) = P ∧ primeOf (lieMark red (x := x) l) = Q ∧
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val ∧
      ∃ (F : G.Flag) (d : F.Data), ResidualProducts d x₀ c l := by
  obtain ⟨c, l, x₀, hP, hQ, h₀, hl, _, _⟩ := recover_invariant_marks red x P Q hc hp
  have hg : primeOf c ≠ primeOf (groupOne red x) := by
    intro h
    exact hv (hP.symm.trans (congrArg (fun z => primeOf (groupMark z)) (primeOf_injective h)))
  have hm := (ambient_iff_marks red x c l).mpr ⟨x₀, h₀, hl⟩
  obtain ⟨c', l', z, he, he', hb, hb', hf⟩ :=
    theoremC_completed_products red x _ _ (primeOf_closed c) hm hg
  have hqc : IsClosed ({Q} : Set (PrimeSpectrum (lieRing red x))) := by
    rw [← hQ]
    exact primeOf_closed _
  exact ⟨hqc, mt (invariant_vertex_iff red x P Q hp).mpr hv, c', l', z,
    (congrArg (fun a => primeOf (groupMark a)) (primeOf_injective he)).trans hP,
    (congrArg (fun a => primeOf (lieMark red (x := x) a)) (primeOf_injective he')).trans hQ,
    hb, hb', hf⟩

end
end SchemeMarked

#print axioms SchemeMarked.theoremC_invariant_products
