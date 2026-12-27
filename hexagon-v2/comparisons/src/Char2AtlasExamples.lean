import Char2AtlasUniform
import Char2AtlasSuppliedDescent

/-! Instantiate the comparison on the actual three coordinate spectra,
including the specific choice of E as the fraction ring of R. -/
namespace Char2Atlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit PhaseTwo.Trace
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical cupMap cup_bijective)
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}

/-- A splitting on an actual affine spectrum, without universal geometric hypotheses. -/
def Base.Realized (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) [IsDomain R] : Prop :=
  let E := FractionRing R
  letI := Base.localRings K R E
  ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
    ∃ τ : Operator (Base.rings K R E) 1, Compatible d C D τ Base.self (Base.action X E) τ

variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}

def Base.OrbitCase (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (C : R →+ R), OnOpens red d X C ∧ GivenSheaf.All red d X C ∧
    OrbitResults red X ∧ Base.Realized d X C ∧
    let E := FractionRing R
    letI := Base.localRings K R E
    (∀ y, NormalAlong (Base.rings K R E) ((Base.action X E).orbitClosure y)) ∧
      GlobalSections (Base.rings K R E)


theorem OrbitComparison.realized [IsAlgClosed K] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (h : OrbitComparison red d X) : Base.OrbitCase red d X := by
  obtain ⟨⟨C, hc, hs⟩, _, _, ho⟩ := h
  let hd : IsDomain R := hc.all.choose
  exact ⟨hd, C, hs.on_opens, GivenSheaf.descent red hc, ho,
    hs.base (FractionRing R), ho.base (FractionRing R)⟩

variable [IsAlgClosed K]

theorem lemma8_1_base (red : G.Reductive) (d : F.Data) :
    ∃ (_ : IsDomain (Untwist K G.T)) (C : Untwist K G.T →+ Untwist K G.T),
      Simultaneous red d (G.tateUntwist red.smooth) C ∧
      OnOpens red d (G.tateUntwist red.smooth) C ∧
      GivenSheaf.All red d (G.tateUntwist red.smooth) C ∧
      Base.Realized d (G.tateUntwist red.smooth) C := by
  obtain ⟨p, _, C, _, hc, hs⟩ := lemma8_1 red d
  let hd : IsDomain (Untwist K G.T) := hc.all.choose
  let := finite_untwist_tate red p
  let : IsIntegrallyClosed (Untwist K G.T) := ((CharTwo.theoremA K).at_group G red).tate_ring.normal
  exact ⟨hd, C, hs, hs.on_opens, GivenSheaf.descent red hc,
    hs.base (FractionRing (Untwist K G.T))⟩

theorem theorem8_6_base (red : G.Reductive) (d : F.Data) (x : Null G) :
    Base.OrbitCase red d (firstUntwist (lieAct red x) red.smooth) ∧
    Base.OrbitCase red d (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨hl, hg⟩ := theorem8_6 red d x
  obtain ⟨_, ⟨_, h₁, h₂⟩, _⟩ := paired_face.{0} red d x
  obtain ⟨p, _, _, _, _, _⟩ := lemma8_1 red d
  let := finite_untwist_tate red p
  let := Algebra.FiniteType.of_surjective (cupMap red) (cup_bijective red).2
  let := Algebra.FiniteType.of_surjective (lieU red x) (lieU_surj red x)
  let := Algebra.FiniteType.of_surjective (groupU red x) (groupU_surj red x)
  let : IsIntegrallyClosed (Untwist K (lieRing red x)) := h₁.ring.normal
  let : IsIntegrallyClosed (Untwist K (groupAction red x).firstInvariants) := h₂.ring.normal
  exact ⟨hl.realized, hg.realized⟩

end
end Char2Atlas
