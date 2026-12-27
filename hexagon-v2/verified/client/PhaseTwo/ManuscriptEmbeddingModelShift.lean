import PhaseTwo.ManuscriptEmbeddingModelNumerator
import PhaseTwo.ManuscriptEmbeddingModelOpen
import PhaseTwo.ManuscriptEmbeddingModelOrbit

/-!
# Zeros of an equivariant section along the open orbit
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [IsDomain R] [IsNoetherianRing R] [Algebra.FiniteType K A]
    {T : Subalgebra K E} {P : Ideal T} {Q : Ideal R} {a : T} {v : S}

theorem stable_zeros (hp : Divisor P) (hh : CommonPoint Q P)
    (H : Subgroup (G.Point K)) (hH : G.Connected (H : Set (G.Point K)))
    (f : S →ₗ[K] T) (hv : f v = 1) (ha : a ≠ 0) (i : ℕ)
    (he : ∀ g ∈ H, ∃ z ∈ P,
      translate X E g a * ((f (Y.act g v) : T) : E)^i = (z : T)) :
    ∀ g ∈ H, ∀ z ∈ Q, X.act g z ∈ Q := by
  obtain ⟨L,I,ht,hs⟩ := hh
  have hq := (compare hs).mpr ((compare ht).mp hp)
  obtain ⟨b,c,hb,hc⟩ := hs.present (ht.base a).choose
  change (a : E) * algebraMap R E b = algebraMap R E c at hc
  have hn : c ≠ 0 := by
    intro h0
    have h₀ : (a : E) ≠ 0 := fun h => ha (Subtype.ext h)
    have h₁ : b ≠ 0 := fun h => hb (h.symm ▸ Q.zero_mem)
    exact mul_ne_zero h₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr h₁)
      (hc.trans (by rw [h0,map_zero]))
  apply stable_from_one hq hn H hH
  have hv' : f v ∉ P := by rw [hv]; exact hp.1.one_notMem
  apply dense_translates H hH f P hv' (Y := Y)
  intro g hg hu
  obtain ⟨z,hz,he'⟩ := he g hg
  exact numerator ht hs hc g (u := f (Y.act g v) ^ i)
    (by rw [Subalgebra.coe_pow];exact he') (mt (hp.1.mem_of_pow_mem i) hu) hz

end
end PhaseTwo.ManuscriptEmbedding.Model
