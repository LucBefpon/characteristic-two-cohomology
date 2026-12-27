import PhaseTwo.ManuscriptEmbeddingModelHeight

/-!
# Divisibility of a numerator at a common point of two charts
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
    {T L : Subalgebra K E} {P : Ideal T} {I : Ideal L} {Q : Ideal R}

theorem numerator (ht : Stalk P L I) (hs : Stalk Q L I) {a u z : T} {b c : R}
    (he : (a : E) * algebraMap R E b = algebraMap R E c)
    (g : G.Point K) (hg : translate X E g a * (u : E) = z)
    (hu : u ∉ P) (hz : z ∈ P) : X.act g c ∈ Q := by
  obtain ⟨h₁,h₂⟩ := ht.satisfies hu (x := translate X E g a) (a := z) hg
  obtain ⟨h₃,_⟩ := hs.base (X.act g b)
  obtain ⟨h₄,h₅⟩ := hs.base (X.act g c)
  apply h₅.mp
  have ee : (⟨_,h₁⟩ : L) * (⟨_,h₃⟩ : L) = ⟨_,h₄⟩ := by
    apply Subtype.ext
    have h := congrArg (translate X E g) he
    rw [map_mul,translate_base,translate_base] at h
    exact h
  rw [←ee]
  exact I.mul_mem_right _ (h₂.mpr hz)

end
end PhaseTwo.ManuscriptEmbedding.Model
