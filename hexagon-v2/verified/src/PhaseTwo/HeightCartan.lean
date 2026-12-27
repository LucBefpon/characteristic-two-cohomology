import PhaseTwo.HeightRationalIso
import PhaseTwo.HeightSymbolsConvert
import PhaseTwo.HeightSymbolsDegree

/-! # One Cartan presentation carrying both gradings

The input algebra R has its ordinary scalar structure. Only R over the
algebraically closed comparison field is untwisted.
-/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

variable [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data)

structure Presentation (s : G.Smooth) (d : F.Data) (X : G.AlgebraAction R)
    (J : ℤ → Submodule K R) (P : ℕ → Submodule K R) where
  factor : Representation.FactorsFrobenius X.rep
  equiv : Untwist K R ≃ₐ[K] d.Cartan
  action : G.AlgebraAction d.Cartan
  translation : d.Translates action
  rational : RationalIso (X.untwist s factor) action equiv
  row : ∀ m z, equiv z ∈ d.cartanPiece d.height m ↔ z ∈ Untwist.sub (J m)
  degree : ∀ (q : ℕ) z, equiv z ∈ d.cartanPiece d.degree q ↔ z ∈ Untwist.sub (P q)

namespace Presentation
variable {s : G.Smooth} {d : F.Data}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    {I : ℤ → Submodule K S} {Q : ℕ → Submodule K S}
    {e : R ≃ₐ[K] S} (u : Presentation s d Y I Q)

def pull (hf : Representation.FactorsFrobenius X.rep) (he : RationalIso X Y e)
    (hj : ∀ m z, e z ∈ I m ↔ z ∈ J m) (hp : ∀ q z, e z ∈ Q q ↔ z ∈ P q) :
    Presentation s d X J P where
  factor := hf
  equiv := (Untwist.equiv e).trans u.equiv
  action := u.action
  translation := u.translation
  rational := trans (he.untwist s hf u.factor) u.rational
  row m z := (u.row m _).trans (Untwist.equiv_sub (hj m) z)
  degree q z := (u.degree q _).trans (Untwist.equiv_sub (hp q) z)

end Presentation

theorem ext_presentation :
    Nonempty (Presentation red.smooth d (extActions red).gr (H red).grade (Hdegree red)) := by
  obtain ⟨e,Y,Z,hY,hZ,he,hm,hq⟩ := (theoremB red d).1.2.2.2.2.1
  let hf := factors (G := G) (X := G.extAction) (derived_factor (G := G) red.smooth) red.smooth
  let hg := factors (G := G) (X := (extActions red).gr) (extActions red).grFactor red.smooth
  refine ⟨⟨hg,(heightEquiv red d G.extAction hf).trans e,Z,hZ,?_,?_,?_⟩⟩
  · exact trans (heightEquiv_rational red d G.extAction hf hg (extActions red).onGr hY) he
  · intro m z
    exact (hm m _).trans (heightEquiv_grade red d G.extAction hf m z)
  intro q z
  exact (hq q _).trans (geometric_symbols red d G.extAction hf (G.FirstExtq q) z)

end
end PhaseTwo.CohomologyHeight
