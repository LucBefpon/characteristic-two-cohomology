import PhaseTwo.GroundSectionAction
import PhaseTwo.GroundSectionLayer

/-! # Simultaneous height and degree comparison on the ground-field Cartan algebra -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]
variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} {d : F.Data}
variable {R M : Type} [CommRing R] [Algebra K R] [CommRing M] [Algebra K M]
    {X : G.frobeniusTwist.AlgebraAction R} {Y : G.frobeniusTwist.AlgebraAction M}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    {I : ℤ → Submodule K M} {Q : ℕ → Submodule K M}

def piece (d : F.Data) (h : F.P → ℤ) (m : ℤ) : Submodule K (Cartan d) where
  carrier := {z | ∀ i : d.Λ, h i.val ≠ m → read d i z = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add,hx _ hi,hy _ hi,add_zero]
  smul_mem' c x hx i hi := by rw [map_smul,hx _ hi,smul_zero]

/-- A K-algebra presentation by K-valued regular sections of the relative twist.
Every section coefficient is a comodule morphism for the left regular action. -/
structure Isomorphism (d : F.Data) (X : G.frobeniusTwist.AlgebraAction R)
    (J : ℤ → Submodule K R) (P : ℕ → Submodule K R) where
  equiv : R ≃ₐ[K] Cartan d
  action : G.frobeniusTwist.AlgebraAction (Cartan d)
  translation : Translates d action
  rational : RationalIso X action equiv
  row : ∀ m z, equiv z ∈ piece d d.height m ↔ z ∈ J m
  degree : ∀ (q : ℕ) z, equiv z ∈ piece d d.degree q ↔ z ∈ P q

def Isomorphism.pull (p : Isomorphism d Y I Q) {f : R ≃ₐ[K] M}
    (he : RationalIso X Y f) (hj : ∀ m z, f z ∈ I m ↔ z ∈ J m)
    (hq : ∀ q z, f z ∈ Q q ↔ z ∈ P q) : Isomorphism d X J P where
  equiv := f.trans p.equiv
  action := p.action
  translation := p.translation
  rational := CohomologyHeight.trans he p.rational
  row m z := (p.row m (f z)).trans (hj m z)
  degree q z := (p.degree q (f z)).trans (hq q z)

section
variable [Algebra.FiniteType K A] {S : Type} [CommRing S] [Algebra L S]
  {Z : (G.extendField L).AlgebraAction S} {e : R →+* S} {p : Model d X Z e}
  (N : Normalization p) (s : G.Smooth)

theorem piece_iff (h : F.P → ℤ) (m : ℤ) (x : R) :
    N.equiv s x ∈ piece d h m ↔ p.E (e x) ∈ d.cartanPiece h m :=
  forall_congr' fun i => forall_congr' fun _ => N.equiv_support s x i

def present (hm : ∀ m x, p.E (e x) ∈ d.cartanPiece d.height m ↔ x ∈ J m)
    (hq : ∀ (q : ℕ) x, p.E (e x) ∈ d.cartanPiece d.degree q ↔ x ∈ P q) :
    Isomorphism d X J P where
  equiv := N.equiv s
  action := N.action s
  translation := N.translates s
  rational := N.rational s
  row m x := (piece_iff N s _ _ x).trans (hm m x)
  degree q x := (piece_iff N s _ _ x).trans (hq q x)

end

end
end PhaseTwo.GroundSection
