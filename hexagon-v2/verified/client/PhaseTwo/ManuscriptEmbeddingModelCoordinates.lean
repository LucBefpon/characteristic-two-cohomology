import PhaseTwo.ManuscriptEmbeddingModelSection
import PhaseTwo.ManuscriptEmbeddingModelLift
import PhaseTwo.ManuscriptEmbeddingModelPass

/-!
# The nonvanishing conductor section on a standard affine chart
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
    {T : Subalgebra K E} {q : T →ₐ[K] S}

/-- Homogeneous coordinate presentation of a subvariety on a standard open.
The two auxiliary algebras are the ambient and closed cones. Their group
actions respect restriction. The commuting equation identifies all
dehomogenized coefficients with their restrictions to the closed chart. -/
def Coordinates (X : G.AlgebraAction R) {T : Subalgebra K E} (q : T →ₐ[K] S) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (U : Type)
    (_ : CommRing U) (_ : Algebra K U) (_ : IsDomain U) (_ : Algebra.FiniteType K U)
    (V : G.AlgebraAction W) (Z : G.AlgebraAction U) (r : W →ₐ[K] U),
    V.Equivariant Z r ∧ Function.Surjective r ∧
    ∃ (tr : Trivialization X V T) (h : U →ₐ[K] Polynomial S), Standard h ∧
      ∀ w i, q (tr.f i w) = (h (r w)).coeff i

variable [IsDomain S] [IsDomain R] [CharP R 2] [IsNoetherianRing R]
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Coordinates.multiplier (h : Coordinates X q)
    (red : G.Reductive) (d : F.Data) (hb : Boundary X T) :
    ∃ a : T, q a ≠ 0 ∧ q a ∈ conductor S ∧
      ∀ P : Ideal T, Divisor P → a ∈ P → BDivisor F X P := by
  obtain ⟨W,_,_,U,_,_,_,_,V,Z,r,he,hr,tr,f,hf,ht⟩ := h
  obtain ⟨w,_,hw,hn,hc⟩ := lift_good red d he hr
  have hne : f (r w) ≠ 0 := (map_ne_zero_iff _ hf.injective).mpr hn
  obtain ⟨i,hi⟩ : ∃ i, (f (r w)).coeff i ≠ 0 := by
    by_contra! h0
    exact hne (AddMonoidAlgebra.ext <| Finsupp.ext fun i => (h0 i).trans (Polynomial.coeff_zero i).symm)
  have hi' : q (tr.f i w) ≠ 0 := by rwa [ht]
  have hn' : tr.f i w ≠ 0 := fun h0 => hi' (by rw [h0,map_zero])
  exact ⟨_,hi',by rw [ht];exact hf.coeff hc i,fun _ => tr.divisor red d hb hw i hn'⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
