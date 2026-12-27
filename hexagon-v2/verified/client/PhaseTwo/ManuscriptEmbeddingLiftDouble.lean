import PhaseTwo.ManuscriptEmbeddingLiftAverage

/-!
# Extending a regular family to the two flag variables
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open CharTwo.Bar.FiniteGroup
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

variable {a : F.P} {Z : G.Point K → G.Point K → V}

structure Extension (q : d.SectionData) (a : F.P) (f : G.Point K → G.Point K → V)
    (Z : G.Point K → G.Point K → V) : Prop where
  right : ∀ g, Section d a (Z g)
  regular : ∀ h, Regular (fun g => Z g h)
  value : ∀ (g : G.Point K) (u : G.Point K), u ∈ F.U →
    Z g (g*q.representative.n*u) = f g u

def Admits (q : d.SectionData) (ρ : F.P) (f : G.Point K → G.Point K → V) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, ∃ Z, Extension q (m • ρ) f Z

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Admits.sum {ι : Type} (S : Finset ι) (u : ι → G.Point K → G.Point K → V)
    (h : ∀ i, Admits q ρ (u i)) : Admits q ρ (fun g t => ∑ i ∈ S, u i g t) := by
  choose n hn using h
  refine ⟨S.sup n,fun m hm => ?_⟩
  have ex (i : ι) (hi : i ∈ S) := hn i m ((Finset.le_sup (f := n) hi).trans hm)
  choose! z hz using ex
  refine ⟨fun g t => ∑ i ∈ S, z i g t,?_,?_,?_⟩
  · intro g ℓ
    choose! x hx hv using fun i hi => (hz i hi).right g ℓ
    refine ⟨∑ i ∈ S, x i,Submodule.sum_mem _ hx,fun t => ?_⟩
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i hi => hv i hi t
  · intro t
    choose! a ha using fun i hi => (hz i hi).regular t
    refine ⟨∑ i ∈ S, a i,fun g => ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => ha i hi g
  · intro g t ht
    exact Finset.sum_congr rfl fun i hi => (hz i hi).value g t ht


end
end PhaseTwo.ManuscriptEmbedding.Lift
