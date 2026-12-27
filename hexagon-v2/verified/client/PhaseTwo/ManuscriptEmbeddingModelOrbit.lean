import PhaseTwo.ManuscriptEmbeddingComponents

/-!
# Detecting stable divisors from translates of a single function
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsNoetherianRing R] [Algebra.FiniteType K A]
    {Q : Ideal R} {c : R}

theorem stable_from_one (hq : Divisor Q) (hc : c ≠ 0) (H : Subgroup (G.Point K))
    (hH : G.Connected (H : Set (G.Point K))) (h : ∀ g ∈ H, X.act g c ∈ Q) :
    ∀ g ∈ H, ∀ z ∈ Q, X.act g z ∈ Q := by
  let I : Ideal R := ⨅ g : H, Q.comap (X.act g.val).toRingHom
  have mem (z : R) : z ∈ I ↔ ∀ g ∈ H, X.act g z ∈ Q := by
    unfold I
    rw [Submodule.mem_iInf]
    exact ⟨fun hs g hg => hs ⟨g,hg⟩,fun hs g => hs _ g.property⟩
  have hs : ∀ g ∈ H, ∀ z ∈ I, X.act g z ∈ I := by
    intro g hg z hz
    apply (mem _).mpr
    intro t ht
    rw [←AlgHom.comp_apply,←X.act_mul]
    exact (mem _).mp hz _ (H.mul_mem ht hg)
  refine component H hH hs ⟨⟨hq.1,?_⟩,?_⟩
  · intro z hz
    simpa only [X.act_one,AlgHom.id_apply] using (mem _).mp hz 1 H.one_mem
  intro P hp hle
  exact hq.2.2 _ hp.1 (P.ne_bot_iff.mpr ⟨c,hp.2 ((mem _).mpr h),hc⟩) hle

end
end PhaseTwo.ManuscriptEmbedding.Model
