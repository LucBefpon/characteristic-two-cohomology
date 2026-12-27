import PhaseTwo.ManuscriptMinusculeBasis
import PhaseTwo.ManuscriptMinusculeSpinB
import PhaseTwo.ManuscriptMinusculeWeightLattice
import PhaseTwo.ManuscriptEarlyElevenNormalized

/-!
# Minuscule coefficients and the explicit E₇ basis of Examples 11.7 and 11.9
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.DegreeTable

theorem example11_7 (red : G.Reductive) (d : F.Data) :
    ∃ (p : d.RootGroups) (hp : Pinned p),
      ChevalleyNormalized p hp.spaces ∧
      ∀ (lam : F.P) (hm : IsMinuscule d lam),
        initialForm red F d (cascade p) (dominant hm) = sum hp lam ∧
        ∀ hΓ : lam ∈ d.Γ, representative hp hm hΓ ∈ G.FirstExtq (d.degree lam).toNat ∧
          (Hull.incl F.minus).pullExt (representative hp hm hΓ) ≠ 0 := by
  obtain ⟨p,hp⟩ := pinned red d
  exact ⟨p,hp,normalized hp.spaces hp.nd hp.coherent,fun _ hm =>
    ⟨formula hp hm,fun h => ⟨degree hp hm h,restriction hp hm h⟩⟩⟩

theorem e7_basis (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (ht : HasType d typeE7) :
    ∃ (p : d.RootGroups) (hp : Pinned p),
      ChevalleyNormalized p hp.spaces ∧
      ∃ b : Module.Basis Label K ↥(G.FirstExtq 3), ∀ δ : Label,
        (signedTriplesE7 (alTarget δ.val)).card = 45 ∧
        ∃ z : G.polyD.cycles, z.val = indexedCubic hp ht δ ∧
          (b δ).val = G.barExt (G.cupClass z) := by
  obtain ⟨sc⟩ := weights ht hs hc
  obtain ⟨p,hp⟩ := pinned hs.reductive d
  exact ⟨p,hp,normalized hp.spaces hp.nd hp.coherent,indexed_basis hp sc⟩

end
end PhaseTwo.ManuscriptMinuscule
