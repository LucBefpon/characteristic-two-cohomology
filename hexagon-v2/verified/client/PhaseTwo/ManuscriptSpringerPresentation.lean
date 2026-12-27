import PhaseTwo.ManuscriptSpringerCorootBasis
import PhaseTwo.ManuscriptOppositionCentral
import PhaseTwo.SemisimpleCover
import PhaseTwo.ManuscriptSteinbergCenter

/-!
# A geometric presentation of the simply connected cover
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

open PhaseTwo.ManuscriptDetect PhaseTwo.DerivedCover
variable {H : AffineGroup K B} {π : G.Hom H}

/-- A connected reductive group in characteristic p, with the radical
tested on geometric points of the base change. -/
structure ConnectedReductive (p : ℕ) (G : AffineGroup K A) : Prop where
  group : SmoothConnected G
  radical : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
    Radical p (G.extendField L)

/-- A simply connected cover of the derived group, written as a map to
the ambient group. The kernel is central on test algebras. We use the
integral root datum definition of semisimple simple connectivity over
an algebraic closure. -/
structure DerivedIsogeny (p : ℕ) (π : G.Hom H) : Prop where
  source : ConnectedReductive p G
  target : ConnectedReductive p H
  finite : π.pull.toRingHom.Finite
  central : ∀ (T : Type) [CommRing T] [Algebra K T] (z : G.Point T),
    π.point z = 1 → z ∈ Subgroup.center (G.Point T)
  image : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
    ((π.scalarExtension L).point (R := L)).range = _root_.commutator ((H.extendField L).Point L)
  simply : ∃ (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data), CorootBasis d

section Two
variable [CharP K 2]

omit [CharP K 2] in
theorem ConnectedReductive.two (red : G.Reductive) : ConnectedReductive 2 G :=
  ⟨⟨red.smooth,red.connected⟩,fun L _ _ _ => (red.extendField L).radical L⟩

theorem DerivedIsogeny.two [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : H.Reductive) {ρ : G.Hom (Commutator.group red)} (hρ : SchemeCover ρ) :
    DerivedIsogeny 2 ((Commutator.incl red).comp ρ) := by
  have ht := reductive_cover red hρ.reductive hρ.isogeny
  obtain ⟨F,d,_,hc⟩ := source_two (AlgebraicClosure K) red hρ
  exact ⟨.two hρ.reductive,.two red,ht.finite,ht.central,fun L _ _ _ => (ht.image L).derived,
    F,d,corootBasis_iff.mpr hc⟩

end Two

end
end PhaseTwo.ManuscriptSpringer
