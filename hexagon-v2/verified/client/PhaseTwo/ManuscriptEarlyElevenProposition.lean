import PhaseTwo.ManuscriptEarlyElevenNormalized

/-! # Proposition 11.8 for a geometric parabolic -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

/-- Low-degree surjectivity and the two printed representatives for the true
degree-two torus eigenspace of each nonzero even weight. The coordinates,
the standard root subset and the compatible comparison are all constructed. -/
theorem proposition11_8 (d : F.Data) (red : G.Reductive)
    (hi : ι.ClosedImmersion) (sm : P.Smooth) (hb : F.minus ≤ (ι.point (R := K)).range) :
    (∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y) ∧
    ∃ (p : d.RootGroups) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing),
      ChevalleyNormalized p hp ∧ BasisDescription ι hp ht := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hp,hc⟩ := chevalley d red
  exact ⟨proposition11_8_restriction d red hi sm hb,p,hp,rank.central,hc,
    geometric_basis red hi sm hb hp rank.central hd hc⟩

end
end PhaseTwo.Manuscript.Parabolic
