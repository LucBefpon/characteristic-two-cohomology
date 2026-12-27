import PhaseTwo.HeightBigradedExtract
import PhaseTwo.HeightSymbolsConvert

/-! # The exact bigraded image over any field detected in a geometric presentation -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction CohomologyHeight

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {V : Increasing K R} {W : Increasing K S} {f : R →ₐ[K] S}
    {C : Type} [CommRing C] [Algebra L C] {U : Increasing L C} {k : S →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}
    {A' : Type} [CommRing A'] [Algebra L A'] {H' : AffineGroup L A'}
    {F' : H'.Flag} {u : F'.Data} {w : P'.P ≃ₗ[ℤ] F'.P}
    {M : Submodule K R} {N : Submodule K S} {N' : Submodule L C}
    (b : Base W U k)
    (ht : ∀ m, (d.heightFiltration X).space m = Untwist.sub (U.space m))
    (E : d.HeightIso X)

theorem read_degree (q : ℕ)
    (hq : extendSpace b.extends_theta (symbols W N) = symbols U N')
    (hE : ∀ z, E.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (Untwist.sub N') z)
    (z : W.Gr) :
    read b ht E z ∈ d.cartanPiece d.degree q ↔ z ∈ symbols W N := by
  change E.equiv (grEquiv ht (Untwist.of L _ (b.theta z))) ∈ _ ↔ _
  have h (y : d.GrW X) :
      d.inducedPiece X (Untwist.sub N') y ↔ y ∈ symbols (d.heightFiltration X) (Untwist.sub N') := by
    constructor
    · intro h m
      obtain ⟨x,hx,hp,he⟩ := h m
      exact ⟨⟨x,hx⟩,hp,he⟩
    intro h m
    obtain ⟨x,hx,he⟩ := h m
    exact ⟨x.val,x.property,hx,he⟩
  rw [hE,h,convert_symbols ht,← hq]
  exact mem_ground_extend b.extends_theta _ _

def Joint (u : F'.Data) (w : P'.P ≃ₗ[ℤ] F'.P) (q : ℕ) (m : ℤ) (a : d.Cartan) : Prop :=
  a ∈ d.cartanPiece d.degree q ⊓ d.cartanPiece d.height m ∧ Supported u w a

theorem criterion (q : ℕ) (p : V.Preserves W f)
    (r : Extraction V M) (s : Extraction W N) (hf : ∀ x, f (r.proj x) = s.proj (f x))
    (hq : extendSpace b.extends_theta (symbols W N) = symbols U N')
    (hE : ∀ z, E.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (Untwist.sub N') z)
    (hc : Characterization p u w (read b ht E)) (m : ℤ) (z : W.Gr) :
    z ∈ (symbols V M ⊓ V.grade m).map p.grMap.toLinearMap ↔
      Joint u w q m (read b ht E z) := by
  rw [image_piece p r s hf,Joint,Submodule.mem_inf,Submodule.mem_inf,
    read_grade,read_degree b ht E q hq hE,hc.image]

end
end PhaseTwo.HeightBigraded
