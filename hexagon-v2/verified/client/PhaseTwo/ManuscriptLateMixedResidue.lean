import PhaseTwo.ManuscriptLateMixedCoefficients

/-! # Corollary 12.5, the residue pairing for the untwisted action -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.Vertex CharTwo.Vertex.Free CharTwo.Vertex.Regular MvPolynomial
variable [CharP K 2] [IsAlgClosed K] {H : ℤ → C → Prop} {J : Increasing K (Untwist K R)}

theorem residue [IsDomain C] [Algebra.FiniteType K C]
    (E : Transfer.Height K J H) (G : Vertex.Regular.Grading (algebraMap K C) H)
    (hc : Connected K H) (hp : ResiduePairing K H) : Stable K R := by
  classical
  obtain ⟨d,σ,hσ,r,hr⟩ := system_exists G hc
  obtain ⟨chain,N,ht⟩ := hp d σ r hr
  let := hr.finite_residue
  obtain ⟨I,hI,g,w,_,hg,hi,hs⟩ := bounded_residue G (G.top_of_pairing_at ht)
  have hspan := span_of_residue G hr.pos hr.degree hg hs
  obtain ⟨τ,hτ⟩ := complementary G hg hi hs ht
  obtain ⟨j,hj⟩ := Transfer.Height.zero_weight G hr.degree hg hspan
  have hw : Symmetric w := by
    refine ⟨τ j,τ,fun i => ?_⟩
    have := hτ j
    rw [hτ i]
    omega
  let := Transfer.Associated.domain E.equiv E.bottom
  choose s hs' using fun i => E.representative (hr.degree i)
  choose u hu using fun i => E.representative (hg i)
  have U : E.Lifts d w r g s u := ⟨hs',hu⟩
  have hind := independent_of_regular chain hi
  let Q := U.coarse G hr.pos hr.degree hg hind hspan
  let := (aeval (R := K) s).toRingHom.toAlgebra
  let : IsScalarTower K (Poly σ K) (Untwist K R) :=
    IsScalarTower.of_algebraMap_eq fun a => ((aeval (R := K) s).commutes a).symm
  have hm (f : Poly σ K) : algebraMap (Poly σ K) (Untwist K R) f = aeval s f := rfl
  obtain ⟨b,ρ,ht'⟩ := hw
  exact coefficients (Q.moduleBasis hm) (Q.linearCoord hm b)
    (Q.adjoint_of_surjective hm (U.onto_pairing Q hind ht'))

end
end PhaseTwo.ManuscriptLate.Mixed
