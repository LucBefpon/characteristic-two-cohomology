import PhaseTwo.ABComplementRadical

/-! # Unique factorization in a cocharacter parabolic on every test algebra -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}


def multiply (ρ : (splitTorus K 1).Hom G) (ι : L.Hom G) (R : Type) [CommRing R] [Algebra K R]
    (p : radical ρ R × L.Point R) : G.Point R := p.1.val * ι.point p.2

structure Factors (ρ : (splitTorus K 1).Hom G) (ι : L.Hom G)
    (R : Type) [CommRing R] [Algebra K R] : Prop where
  injective : Function.Injective (multiply ρ ι R)
  image : Set.range (multiply ρ ι R) = parabolicOver ρ R

/-- The multiplication map from the contracting radical times L identifies
the product functor with the cocharacter parabolic. -/
def SchemeComplement (ρ : (splitTorus K 1).Hom G) (ι : L.Hom G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R], Factors ρ ι R

theorem Factors.mono (h : Factors ρ ι R) : Function.Injective (ι.point (R := R)) := by
  intro m n e
  exact congrArg Prod.snd (h.injective (a₁ := (1,m)) (a₂ := (1,n))
    (by simp only [multiply,e]))

theorem Factors.range (h : Factors ρ ι R) (m : L.Point R) : ι.point m ∈ parabolicOver ρ R := by
  change ι.point m ∈ (parabolicOver ρ R : Set (G.Point R))
  rw [← h.image]
  exact ⟨(1,m),one_mul _⟩

theorem Factors.lift (h : Factors ρ ι R) (hy : ABReview.Centralizes ρ w) :
    ∃ m : L.Point R, LimitOver ρ (ι.point m) w := by
  have hw : w ∈ Set.range (multiply ρ ι R) := by
    rw [h.image]
    exact ⟨w,constant_limit hy⟩
  obtain ⟨⟨u,m⟩,hu⟩ := hw
  change u.val * ι.point m = w at hu
  have hl := (show LimitOver ρ u.val 1 from u.property).inv.mul (constant_limit hy)
  rw [← hu,inv_mul_cancel_left,inv_one,one_mul,hu] at hl
  exact ⟨m,hl⟩

theorem Factors.unique (h : Factors ρ ι R) {m n : L.Point R} (hm : LimitOver ρ (ι.point m) w)
    (hn : LimitOver ρ (ι.point n) w) : m = n := by
  let u : radical ρ R := ⟨_,hm.ratio hn⟩
  have he : multiply ρ ι R (1,m) = multiply ρ ι R (u,n) :=
    (one_mul _).trans (inv_mul_cancel_right _ _).symm
  exact congrArg Prod.snd (h.injective he)

theorem factors_iff : Factors ρ ι R ↔
    (∀ m : L.Point R, ι.point m ∈ parabolicOver ρ R) ∧
      ∀ w : G.Point R, ABReview.Centralizes ρ w → ∃! m : L.Point R, LimitOver ρ (ι.point m) w := by
  constructor
  · intro h
    refine ⟨h.range,fun w hw => ?_⟩
    obtain ⟨m,hm⟩ := h.lift hw
    exact ⟨m,hm,fun _ hn => h.unique hn hm⟩
  rintro ⟨hr,h⟩
  constructor
  · rintro ⟨a,m⟩ ⟨b,n⟩ e
    change a.val * ι.point m = b.val * ι.point n at e
    obtain ⟨u,hm⟩ := hr m
    obtain ⟨v,hn⟩ := hr n
    have ha := (show LimitOver ρ a.val 1 from a.property).mul hm
    have hb := (show LimitOver ρ b.val 1 from b.property).mul hn
    rw [e,one_mul] at ha
    rw [one_mul] at hb
    obtain rfl := ha.unique hb
    obtain rfl := (h _ hm.fixed).unique hm hn
    exact Prod.ext (Subtype.ext (mul_right_cancel e)) rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a,m⟩,rfl⟩
    exact (parabolicOver ρ R).mul_mem (radical_le a.property) (hr m)
  rintro w ⟨u,hu⟩
  obtain ⟨m,hm,_⟩ := h _ hu.fixed
  exact ⟨(⟨_,hu.ratio hm⟩,m),inv_mul_cancel_right _ _⟩

end
end PhaseTwo.ABComplement
