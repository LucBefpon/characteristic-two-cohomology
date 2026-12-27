import PhaseTwo.ManuscriptMinusculeIndex

/-!
# All 56 signed triple polynomials are representatives of a basis of Ext³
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

open CharTwo.DegreeTable
variable {ht : HasType d typeE7} (hp : Pinned p) (sc : SimplyConnected ht)

/-- The characteristic two formula indexed by the grade-one roots of E₈.
There are no toral variables and all summands have coefficient one. -/
def indexedCubic (hp : Pinned p) (ht : HasType d typeE7) (δ : Label) : G.Q :=
  signedEval hp ht (signedPartPoly typeE7 K (signedTriplesE7 (alTarget δ.val)))

include hp sc
theorem indexed_basis :
    ∃ b : Module.Basis Label K ↥(G.FirstExtq 3), ∀ δ : Label,
      (signedTriplesE7 (alTarget δ.val)).card = 45 ∧
      ∃ z : G.polyD.cycles, z.val = indexedCubic hp ht δ ∧
        (b δ).val = G.barExt (G.cupClass z) := by
  obtain ⟨b,hb⟩ := triple_classes hp sc
  obtain ⟨e,he⟩ := root_index hp sc
  obtain ⟨r,hr⟩ := e8_atamanova_luzgarev_matching.2.2
  refine ⟨b.reindex e,fun δ => ⟨(hr δ).2.2.1,?_⟩⟩
  obtain ⟨z,hz,hc⟩ := hb (e.symm δ)
  have h := he (e.symm δ)
  rw [Equiv.apply_symm_apply] at h
  exact ⟨z,hz.trans (eval_labels hp h).symm,by rw [Module.Basis.reindex_apply];exact hc⟩

end
end PhaseTwo.ManuscriptMinuscule
