import PhaseTwo.HeightImageSpan
import PhaseTwo.HeightImageStrict
import PhaseTwo.HeightImageGround

/-! # The same root datum criterion for strictness and both surjections -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R S C : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra L C]
    {U : Increasing K R} {V : Increasing K S} {f : R →ₐ[K] S}
    {W : Increasing L C} {j : S →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}
    {A' : Type} [CommRing A'] [Algebra L A'] {H' : AffineGroup L A'}
    {F' : H'.Flag} {u : F'.Data} {ι' : G'.Hom H'} {w : P'.P ≃ₗ[ℤ] F'.P}

/-- Unlike the subgroup height in the source, ambient height in the source
requires a root-component condition for strict surjectivity. -/
structure Characterization (p : U.Preserves V f) (u : F'.Data) (w : P'.P ≃ₗ[ℤ] F'.P)
    (c : V.Gr →+* d.Cartan) : Prop where
  image : ∀ z, z ∈ p.grMap.range ↔ Supported u w (c z)
  strict : StrictOnto U V f ↔ WholeComponents d u w
  rees : Function.Surjective p.reesMap ↔ WholeComponents d u w
  graded : Function.Surjective p.grMap ↔ WholeComponents d u w

theorem characterize [Algebra.FiniteType L A'] [Algebra.FiniteType L B']
    (red : G'.Reductive) (red' : H'.Reductive) (hi : ι'.ClosedImmersion)
    (ht : Matches ι' w) (p : U.Preserves V f) (b : Base V W j)
    (h : ∀ m, (d.heightFiltration X).space m = Untwist.sub (W.space m)) (E : d.HeightIso X)
    (hp : ∀ z, z ∈ p.grMap.range ↔ Supported u w (read b h E z)) :
    Characterization p u w (read b h E) := by
  have hg := read_surjective_iff (u := u) (T := U.Gr) b h E red red' hi ht p.grMap hp
  have hs := (strict_iff_gr p (negative b h E)).trans hg
  exact ⟨hp,hs,(strict_iff_rees p).symm.trans hs,hg⟩


end
end PhaseTwo.HeightImage
