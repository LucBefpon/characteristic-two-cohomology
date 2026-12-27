import MarkBridgeRepresentative
import SchemeMarkedInvariant

/-!
# Theorem C, with simultaneous marked comparisons of ambient and closed models

Only the group-side prime is assumed closed. Each entry point constructs
the paired marks, the open representative and all residual data.
-/
namespace MarkBridge
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum PhaseTwo.Rep
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {x x₀ : Null G}
    {c : GroupCoord red x →ₐ[K] K} {l : Coord x.property →ₐ[K] K}

theorem nonvertex (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : l.comp (lieRestrict x) = G.model.atVector x₀.val) (hv : c ≠ groupOne red x) :
    ∃ (F : G.Flag) (d : F.Data) (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      n ≠ 1 ∧ AtRepresentative d x₀ c l n w := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨n, hn, _, ho, w, hw, _⟩ :=
    exists_open_normalizer red d _ (expPoint red x₀).property
  refine ⟨F, d, n, w, ?_, interval d h₀ hl hn ho hw⟩
  rintro rfl
  exact hv (PhaseTwo.Slice.vertex_marks h₀ hl (isConj_one_left.mp hn)).1

/-- The original ambient graph on the two ordinary prime spectra. -/
theorem theoremC (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q)
    (hv : P ≠ primeOf (groupOne red x)) :
    ∃ (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) (x₀ : Null G),
      primeOf c = P ∧ primeOf l = Q ∧
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val ∧
      ∃ (F : G.Flag) (d : F.Data) (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        n ≠ 1 ∧ AtRepresentative d x₀ c l n w := by
  obtain ⟨c, l, x₀, hP, hQ, h₀, hl⟩ := recover_marks red x P Q hc hp
  exact ⟨c, l, x₀, hP, hQ, h₀, hl,
    nonvertex h₀ hl (fun he => hv (hP.symm.trans (congrArg primeOf he)))⟩

/-- Start directly with the invariant spectra and the ambient splitting.
The resulting Tate and Ext squares use fromTate and fromExt themselves. -/
theorem theoremC_invariant (red : G.Reductive) (x : Null G)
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
      ∃ (F : G.Flag) (d : F.Data) (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        n ≠ 1 ∧ AtRepresentative d x₀ c l n w := by
  obtain ⟨c, l, x₀, hP, hQ, h₀, hl, _, _⟩ := recover_invariant_marks red x P Q hc hp
  have hq : IsClosed ({Q} : Set (PrimeSpectrum (lieRing red x))) := hQ ▸ primeOf_closed _
  exact ⟨hq, mt (invariant_vertex_iff red x P Q hp).mpr hv, c, l, x₀, hP, hQ, h₀, hl,
    nonvertex h₀ hl (fun he => hv (hP.symm.trans (congrArg (fun b => primeOf (groupMark b)) he)))⟩

end
end MarkBridge

#print axioms MarkBridge.nonvertex
#print axioms MarkBridge.theoremC
#print axioms MarkBridge.theoremC_invariant
